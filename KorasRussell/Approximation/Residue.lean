module

public import KorasRussell.Approximation.MatrixMoves

/-!
# A generation test using the first residue

The predicate `Spans` is stated in the integral ring. It remains valid
after elementary matrix changes with coefficients of constant reduction.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx

open Quadric

variable {k O A D : Type*} [CommRing k] [CommRing O] [CommRing A] [CommRing D]
  [Algebra k O] [Algebra k A] [Algebra k D]

/-- The diagonal, upper and lower entries and the second scalar
generate the residue algebra. The first scalar is free for reuse. -/
def Spans (k : Type*) [CommRing k] [Algebra k O] (t : O) (p : Frame O) : Prop :=
  ∀ U : Subalgebra k O, (∀ a, t*a ∈ U) →
    p.d ∈ U → p.x ∈ U → p.v ∈ U → p.w ∈ U → ∀ r : O, r ∈ U

/-- A coefficient which is constant on the closed fibre. -/
def Constant (k : Type*) [CommRing k] [Algebra k O] (t c : O) : Prop :=
  ∀ U : Subalgebra k O, (∀ a, t*a ∈ U) → c ∈ U

variable {t c : O} {p q : Frame O}

theorem mem_congr {a b : O} {U : Subalgebra k O} (h : ∀ a, t*a ∈ U)
    (he : t ∣ a-b) (hb : b ∈ U) : a ∈ U := by
  obtain ⟨r, hr⟩ := he
  rw [sub_eq_iff_eq_add.mp hr]
  exact U.add_mem (h _) hb

theorem Constant.zero (k : Type*) [CommRing k] [Algebra k O] (h : t ∣ c) :
    Constant k t c := by
  obtain ⟨a, rfl⟩ := h
  exact fun _ hU => hU a

theorem Constant.one (k : Type*) [CommRing k] [Algebra k O] (h : t ∣ c-1) :
    Constant k t c := fun U hu => mem_congr hu h U.one_mem

theorem Constant.neg (h : Constant k t c) : Constant k t (-c) :=
  fun U hu => U.neg_mem (h U hu)

theorem Spans.congr (hp : Spans k t p) (hd : t ∣ p.d-q.d) (hx : t ∣ p.x-q.x)
    (hv : t ∣ p.v-q.v) (hw : t ∣ p.w-q.w) : Spans k t q :=
  fun U ht a b c d => hp U ht (mem_congr ht hd a) (mem_congr ht hx b)
    (mem_congr ht hv c) (mem_congr ht hw d)

theorem Spans.lower (hp : Spans k t p) (hc : Constant k t c) : Spans k t (p.lower c) := by
  intro U ht hd hx hv hw
  have H := hc U ht
  have hh : p.d ∈ U := by
    have hg : p.d-c*p.x+c*p.x ∈ U := U.add_mem hd (U.mul_mem H hx)
    rwa [sub_add_cancel] at hg
  have hv' : p.v ∈ U := by
    have hg : p.v + 2*c*p.d - c^2*p.x + c^2*p.x ∈ U :=
      U.add_mem hv (U.mul_mem (U.pow_mem H _) hx)
    rw [sub_add_cancel] at hg
    simpa only [add_sub_cancel_right] using
      U.sub_mem hg (U.mul_mem (U.mul_mem (show (2 : O) ∈ U from U.natCast_mem 2) H) hh)
  exact hp U ht hh hx hv' hw

theorem Spans.upper (hp : Spans k t p) (hc : Constant k t c) : Spans k t (p.upper c) := by
  intro U ht hd hx hv hw
  have H := hc U ht
  have hh : p.d ∈ U := by
    have hg : p.d+c*p.v-c*p.v ∈ U := U.sub_mem hd (U.mul_mem H hv)
    rwa [add_sub_cancel_right] at hg
  have hx' : p.x ∈ U := by
    have hg : p.x - 2*c*p.d - c^2*p.v + c^2*p.v ∈ U :=
      U.add_mem hx (U.mul_mem (U.pow_mem H _) hv)
    rw [sub_add_cancel] at hg
    simpa only [sub_add_cancel] using
      U.add_mem hg (U.mul_mem (U.mul_mem (show (2 : O) ∈ U from U.natCast_mem 2) H) hh)
  exact hp U ht hh hx' hv hw

/-- Residues lifted to an integral ring from a subalgebra of the
punctured completion. -/
def residues (g : O →ₐ[k] D) (t : O) (S : Subalgebra k D) : Subalgebra k O where
  carrier := {a | ∃ b : O, g b ∈ S ∧ t ∣ a-b}
  algebraMap_mem' c := ⟨algebraMap k O c, by rw [g.commutes]; exact S.algebraMap_mem _,
    by simp⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  one_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    refine ⟨u+v, by rw [map_add]; exact S.add_mem hu hv, ?_⟩
    convert dvd_add hu' hv' using 1
    ring
  mul_mem' := by
    rintro a b ⟨u,hu,hu'⟩ ⟨v,hv,hv'⟩
    refine ⟨u*v, by rw [map_mul]; exact S.mul_mem hu hv, ?_⟩
    convert dvd_add (hu'.mul_right b) (hv'.mul_left u) using 1
    ring

theorem residues_mem (g : O →ₐ[k] D) (S : Subalgebra k D) (t : O) {a : O}
    (h : g a ∈ S) : a ∈ residues g t S := ⟨a, h, by simp⟩

theorem residues_mul (g : O →ₐ[k] D) (S : Subalgebra k D) (t a : O) :
    t*a ∈ residues g t S := ⟨0, by simp, by simp⟩

variable [TopologicalSpace D]

/-- Identify the integral ring with the specified subalgebra of the
localized completion and its parameter with the image of the one on
the actual punctured base. -/
structure Realization (E : Evaluation k A D) (t : O) (g : O →ₐ[k] D)
    (M : Parameter k D) : Prop where
  param : g t = M.t
  actual : E.f E.t = M.t
  inv : E.f E.s = M.s
  ring : g.range = M.O
  compatible : M.Compatible

variable {E : Evaluation k A D} {g : O →ₐ[k] D} {M : Parameter k D}

theorem Realization.full (h : Realization E t g M) (hp : Spans k t p)
    (U : Subalgebra k D) (hU : E.Fixed U) (hd : g p.d ∈ U) (hx : g p.x ∈ U)
    (hv : g p.v ∈ U) (hw : g p.w ∈ U) : ∀ a : D, a ∈ U := by
  have hr := hp (residues g t U) (residues_mul _ _ _) (residues_mem _ _ _ hd)
    (residues_mem _ _ _ hx) (residues_mem _ _ _ hv) (residues_mem _ _ _ hw)
  apply h.compatible.full_of_integral hU.closed (h.actual ▸ hU.t) (h.inv ▸ hU.s)
  intro a ha
  rw [← h.ring] at ha
  obtain ⟨b, rfl⟩ := ha
  obtain ⟨c, hc, d, he⟩ := hr b
  exact ⟨_, hc, g d, by rw [← h.ring]; exact ⟨_, rfl⟩,
    by rw [← h.param, ← map_mul, ← map_add, ← he, add_sub_cancel]; rfl⟩

end KorasRussell.Approx
