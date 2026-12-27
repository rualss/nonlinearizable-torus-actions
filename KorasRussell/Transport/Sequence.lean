module

public import KorasRussell.Transport.Release
public import KorasRussell.Transport.Ends

/-!
# Realizing the polynomial path on the punctured line

For each sufficiently large index the two input scalars are written by
successive admissible shifts. All later changes are reversible operations
over the punctured base, including the affine change between the two
columns. The matrix rescaling changes the exponent of the quadric.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet Quadric Approx Filter Topology

variable {k A D : Type*} [Field k] [CharZero k] [CommRing A] [CommRing D]
  [Algebra k A] [Algebra k D] [TopologicalSpace D] [IsTopologicalRing D]
  {E : Evaluation k A D} {M : Parameter k D}
  {p : Surface D} {P : Powers} {L : Subalgebra k D} {N : Parameter k L} {q : Patch L}

namespace Input
variable (I : Input L p P M.t M.s)

def beginAt (l : ℕ) : Frame D :=
  {p.patch.input P M.t with u := eval (M.t^l) I.u, w := eval (M.t^l) I.w}

def afterFirst (l : ℕ) : Frame D :=
  {(I.matrix.map (evalRingHom (M.t^l))) with u := eval (M.t^l) I.u, w := eval (M.t^l) I.w}

def afterLower (l : ℕ) (f : D[X]) : Frame D :=
  (I.afterFirst l).lower (eval (M.t^l) f)

def secondColumn (l : ℕ) (f : D[X]) : Frame D :=
  {I.afterLower l f with u := eval (M.t^l) I.w, w := eval (M.t^l) I.scalar}

theorem init_reach (H : Submodel M p.patch L N q) (hM : M.Compatible)
    (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (h : ∀ w : D, E.Reach (E.t^P.n) {p.source (M.t^P.m) (M.t^P.e) with w := w}) :
    ∀ᶠ l in atTop, E.Reach (E.t^P.n) (I.beginAt l) := by
  filter_upwards [H.input_eventually hM P I.hz I.hv] with l hl
  have h₀ := (h (eval (M.t^l) I.w)).scaleU_pow l (P.e*2)
  rw [ht,hs,pow_mul] at h₀
  let a := p.x + M.t^l*I.a + (M.t^l)^2*I.r
  have ha : a ∈ L := L.add_mem (L.add_mem H.contains.x
    (L.mul_mem (L.pow_mem H.t_mem _) I.ha))
    (L.mul_mem (L.pow_mem (L.pow_mem H.t_mem _) _) I.hr)
  have he : eval (M.t^l) I.u = M.t^l * (M.s^P.e)^2 * p.y + a := by
    rw [u,path_eval]
    unfold ξ a
    ring
  unfold beginAt
  rw [he]
  apply h₀.shiftU
  intro U hU hd hx hv hw
  have hz : vary M.t I.z I.v p.z l ∈ U := by
    change eval (M.t^l) I.w ∈ U at hw
    rw [w,path_eval] at hw
    exact hw
  exact hl U hU.closed ⟨ht ▸ hU.t, hs ▸ hU.s,hd,hx,hv,hz⟩ ha

omit [CharZero k] in
theorem first_reach (ht : E.f E.t = M.t) (hs : E.f E.s = M.s) (l : ℕ)
    (h : E.Reach (E.t^P.n) (I.beginAt l)) :
    E.Reach (E.t^P.n) (I.afterFirst l) := by
  let Q := p.patch.input P M.t
  let b := M.t^P.e
  let bi := M.s^P.e
  let f := parameterQ Q b bi I.u I.w
  have h₀ : eval 0 (invariantQ Q b I.u I.w) = 0 :=
    invariant_zero p _ _ (head_path _ _ _) (head_path _ _ _)
  have hx : E.Reach (E.t^P.n)
      ((I.beginAt l).twist (I.beginAt l).u (I.beginAt l).w (eval (M.t^l) f)) := by
    apply h.first
    intro S hS hu hw hq
    have hT : M.t ∈ S := ht ▸ hS.t
    have hI : M.s ∈ S := hs ▸ hS.s
    unfold f parameterQ
    rw [eval_mul, eval_neg, eval_C,
      tail_at _ h₀ (powers_unit M.st l), invariant_eval]
    exact S.mul_mem (S.neg_mem (S.pow_mem hI _))
      (S.mul_mem (S.pow_mem hI _) (S.add_mem hq
        (S.mul_mem (S.pow_mem (S.pow_mem hT _) _) hu)))
  have he : (evalRingHom (M.t^l)).comp C = RingHom.id D := RingHom.ext fun _ => eval_C
  have he' : I.matrix.map (evalRingHom (M.t^l)) =
      Q.twist (eval (M.t^l) I.u) (eval (M.t^l) I.w) (eval (M.t^l) f) := by
    change ((Q.map C).twist I.u I.w f).map _ = _
    rw [Frame.map_twist,Frame.map_map,he,Frame.map_id]
    rfl
  rw [afterFirst,he']
  exact hx

omit [CharZero k] in
theorem lower_reach (ht : E.f E.t = M.t) (hs : E.f E.s = M.s) (l : ℕ)
    {f : D[X]} (hf : AllowedLower k M.t M.s I.matrix.x I.u I.w f)
    (h : E.Reach (E.t^P.n) (I.afterFirst l)) :
    E.Reach (E.t^P.n) (I.afterLower l f) :=
  h.lower _ (fun S hS => hf l S (ht ▸ hS.t) (hs ▸ hS.s))

omit [CharZero k] in
theorem column_reach (ht : E.f E.t = M.t) (hs : E.f E.s = M.s) (l : ℕ)
    (f : D[X]) (h : E.Reach (E.t^P.n) (I.afterLower l f)) :
    E.Reach (E.t^P.n) (I.secondColumn l f) := by
  let q := I.afterLower l f
  have h₀ := h.scaleU_pow 0 P.j
  rw [ht,hs,pow_zero,one_mul] at h₀
  have h₁ := h₀.shiftU (-(q.x*(M.s^P.e)^2)) (fun S hS _ hx _ _ =>
    S.neg_mem (S.mul_mem hx (S.pow_mem (S.pow_mem (show M.s ∈ S from hs ▸ hS.s) _) _)))
  have he : eval (M.t^l) I.scalar = M.s^P.j*q.u + -(q.x*(M.s^P.e)^2) := by
    rw [scalar,eval_mul,eval_C,eval_sub,eval_mul,eval_C]
    change (M.t^P.m*q.u-q.x)*(M.s^P.e)^2 = _
    rw [← P.ac M.s, mul_comm (M.s^P.m), sub_mul]
    have hpow := powers_unit M.ts P.m
    linear_combination q.u*M.s^P.j*hpow
  rw [secondColumn,he]
  exact h₁.swap

omit [CharZero k] in
theorem last_reach (hs : E.f E.s = M.s) (l : ℕ) (f : D[X])
    (h : E.Reach (E.t^P.n) (I.secondColumn l f)) :
    E.Reach (E.t^P.j) ((I.result f).map (evalRingHom (M.t^l))) := by
  have h₁ := h.last (-(M.s^P.e)) (fun U hU =>
    U.neg_mem (U.pow_mem (show M.s ∈ U from hs ▸ hU.s) _))
  have h₂ := h₁.rescale P.m
  have he : (E.s^P.m)^2 * E.t^P.n = E.t^P.j := by
    have hN : P.n = P.m*2 + P.j := by unfold Powers.n; rw [← P.balance]; omega
    rw [hN,pow_add,← pow_mul,← mul_assoc,← mul_pow,mul_comm E.s,E.ts,one_pow,one_mul]
  rw [he,hs] at h₂
  let φ := evalRingHom (M.t^l)
  have h₃ : (I.matrix.lower f).map φ =
      (I.matrix.map φ).lower (eval (M.t^l) f) := by
    ext <;> simp [φ,Frame.map,Frame.lower,eval_ofNat]
  have h₄ : (I.finalMatrix f).map φ =
      rescale (M.s^P.m) (((I.matrix.map φ).lower (eval (M.t^l) f)).twist (eval (M.t^l) I.w)
        (-eval (M.t^l) I.scalar) (-(M.s^P.e))) := by
    rw [finalMatrix, rescale_map, Frame.map_twist, h₃]
    simp only [map_neg, show φ (C (M.s^P.m)) = _ from eval_C,
      show φ (C (M.s^P.e)) = _ from eval_C]
    rfl
  convert h₂ using 1
  have hd := congrArg Frame.d h₄
  have hx := congrArg Frame.x h₄
  have hv := congrArg Frame.v h₄
  exact Frame.ext hd hx hv rfl rfl

theorem reached (H : Submodel M p.patch L N q) (hM : M.Compatible)
    (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (h : ∀ w : D, E.Reach (E.t^P.n) {p.source (M.t^P.m) (M.t^P.e) with w := w})
    {f : D[X]} (hf : AllowedLower k M.t M.s I.matrix.x I.u I.w f) :
    ∀ᶠ l in atTop, E.Reach (E.t^P.j) ((I.result f).map (evalRingHom (M.t^l))) := by
  filter_upwards [I.init_reach H hM ht hs h] with l hl
  exact I.last_reach hs l f (I.column_reach ht hs l f (I.lower_reach ht hs l hf
    (I.first_reach ht hs l hl)))

end Input
end KorasRussell.Stable
