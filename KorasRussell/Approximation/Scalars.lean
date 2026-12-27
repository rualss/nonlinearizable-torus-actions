module

public import KorasRussell.Approximation.Reach

/-! # Reversible operations on the free coordinates -/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx.Evaluation

open Quadric

variable {k A D : Type*} [CommRing k] [CommRing A] [CommRing D] [Algebra k A] [Algebra k D]
    (E : Evaluation k A D)

/-- The subalgebra determined by a list of retained entries, including
the two functions defining the punctured line. -/
def retained (H : Frame A → Subalgebra k A → Prop) (q : Frame A) : Subalgebra k A where
  carrier := {a | ∀ U : Subalgebra k A, E.t ∈ U → E.s ∈ U → H q U → a ∈ U}
  algebraMap_mem' c U _ _ _ := U.algebraMap_mem c
  add_mem' ha hb U ht hs h := U.add_mem (ha U ht hs h) (hb U ht hs h)
  mul_mem' ha hb U ht hs h := U.mul_mem (ha U ht hs h) (hb U ht hs h)
  zero_mem' U _ _ _ := U.zero_mem
  one_mem' U _ _ _ := U.one_mem

variable [TopologicalSpace D] [IsTopologicalRing D]

structure Fixed (U : Subalgebra k D) : Prop where
  closed : IsClosed (U : Set D)
  t : E.f E.t ∈ U
  s : E.f E.s ∈ U

theorem fixed_allowed (p : Frame D) (H : Frame A → Subalgebra k A → Prop) :
    E.Fixed (E.allowed p (E.retained H)) :=
  ⟨E.closed_allowed _ _, E.constant _ _ _ (fun _ _ h _ _ => h),
    E.constant _ _ _ (fun _ _ _ h _ => h)⟩

variable {E} {p : Frame D} {δ : A}

omit [IsTopologicalRing D] in
theorem Reach.swap (h : E.Reach δ p) :
    E.Reach δ ⟨p.d,p.x,p.v,p.w,p.u⟩ := by
  apply h.apply (g := fun r => ⟨r.d,r.x,r.v,r.w,r.u⟩) (by fun_prop)
  intro q hq hg
  refine ⟨⟨q.d,q.x,q.v,q.w,q.u⟩, hq, ?_, rfl⟩
  exact hg.of_recovery fun _ _ _ hr => ⟨hr.d, hr.x, hr.v, hr.w, hr.u⟩

theorem Reach.scaleU (h : E.Reach δ p) (a b : A) (hab : b*a = 1)
    (hb : ∀ U : Subalgebra k A, E.t ∈ U → E.s ∈ U → b ∈ U) :
    E.Reach δ {p with u := E.f a * p.u} := by
  apply h.apply (g := fun r => {r with u := E.f a * r.u}) (by fun_prop)
  intro q hq hg
  refine ⟨{q with u := a*q.u}, hq, ?_, ?_⟩
  · apply hg.of_recovery
    intro U ht hs hr
    refine ⟨hr.d, hr.x, hr.v, ?_, hr.w⟩
    have hu : b*(a*q.u) ∈ U := U.mul_mem (hb U ht hs) hr.u
    rwa [← mul_assoc, hab, one_mul] at hu
  · ext <;> simp [value, Frame.map, map_mul]

theorem Reach.scaleU_pow (h : E.Reach δ p) (l m : ℕ) :
    E.Reach δ {p with u := (E.f E.t ^ l * E.f E.s ^ m) * p.u} := by
  have he : (E.s^l * E.t^m) * (E.t^l * E.s^m) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, mul_comm E.s E.t, E.ts, one_pow, one_pow,
      one_mul]
  simpa only [map_mul, map_pow] using h.scaleU _ _ he
    (fun U ht hs => U.mul_mem (U.pow_mem hs l) (U.pow_mem ht m))

theorem Reach.shiftU (h : E.Reach δ p) (a : D)
    (ha : ∀ U : Subalgebra k D, E.Fixed U →
      p.d ∈ U → p.x ∈ U → p.v ∈ U → p.w ∈ U → a ∈ U) :
    E.Reach δ {p with u := p.u + a} := by
  let H := fun q : Frame A => fun U : Subalgebra k A =>
    q.d ∈ U ∧ q.x ∈ U ∧ q.v ∈ U ∧ q.w ∈ U
  let B := E.retained H
  have hm : a ∈ E.allowed p B :=
    ha _ (E.fixed_allowed p H)
      (E.law p B Frame.continuous_d Frame.d (fun _ _ _ _ h => h.1) (fun _ => rfl))
      (E.law p B Frame.continuous_x Frame.x (fun _ _ _ _ h => h.2.1) (fun _ => rfl))
      (E.law p B Frame.continuous_v Frame.v (fun _ _ _ _ h => h.2.2.1) (fun _ => rfl))
      (E.law p B Frame.continuous_w Frame.w (fun _ _ _ _ h => h.2.2.2) (fun _ => rfl))
  apply h.modify hm (fun c r => {r with u := r.u+c}) (by fun_prop)
  intro q hq hg b hb
  refine ⟨{q with u := q.u+b}, hq, ?_, ?_⟩
  · apply hg.of_recovery
    intro U ht hs hr
    have h' := hb U ht hs ⟨hr.d,hr.x,hr.v,hr.w⟩
    refine ⟨hr.d, hr.x, hr.v, ?_, hr.w⟩
    simpa only [add_sub_cancel_right] using U.sub_mem (show q.u+b ∈ U from hr.u) h'
  · ext <;> simp [value, Frame.map, map_add]

theorem Reach.shiftW (h : E.Reach δ p) (a : D)
    (ha : ∀ U : Subalgebra k D, E.Fixed U →
      p.d ∈ U → p.x ∈ U → p.v ∈ U → p.u ∈ U → a ∈ U) :
    E.Reach δ {p with w := p.w + a} := (h.swap.shiftU a ha).swap

theorem Reach.replaceU (h : E.Reach δ p) (a : D)
    (ha : ∀ U : Subalgebra k D, E.Fixed U →
      p.d ∈ U → p.x ∈ U → p.v ∈ U → p.w ∈ U → ∀ r : D, r ∈ U) :
    E.Reach δ {p with u := a} := by
  simpa only [add_sub_cancel] using h.shiftU (a-p.u)
    (fun U hU hd hx hv hw => ha U hU hd hx hv hw _)

theorem Reach.replaceW (h : E.Reach δ p) (a : D)
    (ha : ∀ U : Subalgebra k D, E.Fixed U →
      p.d ∈ U → p.x ∈ U → p.v ∈ U → p.u ∈ U → ∀ r : D, r ∈ U) :
    E.Reach δ {p with w := a} := (h.swap.replaceU a ha).swap

theorem Reach.rescale (h : E.Reach δ p) (l : ℕ) :
    E.Reach ((E.s^l)^2 * δ)
      {p with d := E.f E.s ^ l * p.d, x := E.f E.s ^ l * p.x, v := E.f E.s ^ l * p.v} := by
  let c := E.f E.s ^ l
  apply h.apply (g := fun r => {r with d := c*r.d, x := c*r.x, v := c*r.v}) (by fun_prop)
  intro q hq hg
  refine ⟨{q with d := E.s^l*q.d, x := E.s^l*q.x, v := E.s^l*q.v}, ?_, ?_, ?_⟩
  · change (E.s^l*q.d)^2 + (E.s^l*q.x)*(E.s^l*q.v) = _
    unfold Frame.Quad at hq
    linear_combination (E.s^l)^2 * hq
  · apply hg.of_recovery
    intro U ht _ hr
    have aux (a : A) (h : E.s^l*a ∈ U) : a ∈ U := by
      have hh := U.mul_mem (U.pow_mem ht l) h
      rwa [← mul_assoc, ← mul_pow, E.ts, one_pow, one_mul] at hh
    exact ⟨aux _ hr.d, aux _ hr.x, aux _ hr.v, hr.u, hr.w⟩
  · ext <;> simp [value, Frame.map, c, map_mul, map_pow]

end KorasRussell.Approx.Evaluation
