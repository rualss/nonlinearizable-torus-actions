module

public import Torus.Weights
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The associated graded algebra for a weighted presentation

For π : ℂ[X] → A, the m-th filtered piece consists of images of polynomials
of weight at most m. We present gr A by quotienting ℂ[X] by the homogeneous
initial ideal of ker π. Theorems `class_eq`, `decompose`, `project` and
`product` identify this presentation with the direct sum of the successive
quotients and their usual multiplication. We allow negative weights.
-/

@[expose] public section
noncomputable section
namespace Torus.Graded
open MvPolynomial Weight

variable {σ A : Type*} [CommRing A] [Algebra ℂ A]
variable (w : σ → ℤ) (π : Poly σ →ₐ[ℂ] A)

def Filtered (m : ℤ) (x : A) : Prop := ∃ p, Below w p m ∧ π p = x

/-- Precisely the least-degree assumption of the lemma. -/
def Separated : Prop := ∀ x : A, x ≠ 0 → ∃ m, Filtered w π m x ∧ ¬Filtered w π (m-1) x

def Initial (q : Poly σ) : Prop :=
  ∀ m, ∃ p, Below w p m ∧ π p = 0 ∧ piece w m p = piece w m q

variable {w π} {q p : Poly σ} {m n : ℤ}

theorem init_zero : Initial w π 0 :=
  fun _ => ⟨0,fun _ _ => map_zero _,map_zero _,rfl⟩

theorem Initial.add (hp : Initial w π p) (hq : Initial w π q) : Initial w π (p+q) := by
  intro i
  obtain ⟨a,ha,ha',ea⟩ := hp i
  obtain ⟨b,hb,hb',eb⟩ := hq i
  exact ⟨a+b,ha.add hb,by rw [map_add,ha',hb',add_zero],by rw [map_add,map_add,ea,eb]⟩

theorem Initial.mul_hom (hp : Initial w π p) (hq : IsWeightedHomogeneous w q n) :
    Initial w π (p*q) := by
  intro i
  obtain ⟨a,ha,ha',ea⟩ := hp (i-n)
  refine ⟨a*q,(ha.mul (below_hom hq)).mono (by omega),by rw [map_mul,ha',zero_mul],?_⟩
  rw [piece_mul hq,piece_mul hq,ea]

theorem Initial.mul (hp : Initial w π p) (q : Poly σ) : Initial w π (q*p) := by
  rw [mul_comm,← split w q,Finset.mul_sum]
  exact Finset.sum_induction _ (Initial w π) (fun _ _ => Initial.add) init_zero
    (fun _ _ => hp.mul_hom (weightedHomogeneousComponent_isWeightedHomogeneous _ _))

variable (w π)
def ideal : Ideal (Poly σ) where
  carrier := {q | Initial w π q}
  zero_mem' := init_zero
  add_mem' := Initial.add
  smul_mem' q _ h := Initial.mul h q

abbrev Gr := Poly σ ⧸ ideal w π
abbrev proj : Poly σ →ₐ[ℂ] Gr w π := Ideal.Quotient.mkₐ ℂ _
def Pure (m : ℤ) (x : Gr w π) := ∃ p, IsWeightedHomogeneous w p m ∧ proj w π p = x

theorem surj : Function.Surjective (proj w π) := Ideal.Quotient.mkₐ_surjective _ _

theorem eq_zero (p : Poly σ) : proj w π p = 0 ↔ Initial w π p :=
  Ideal.Quotient.eq_zero_iff_mem

variable {w π}

theorem class_zero (hp : Below w p m) :
    proj w π (piece w m p) = 0 ↔ Filtered w π (m-1) (π p) := by
  have hh := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) m p
  rw [eq_zero]
  constructor
  · intro h
    obtain ⟨b,hb,hb',he⟩ := h m
    rw [show piece w m (piece w m p) = _ from hh.weightedHomogeneousComponent_same] at he
    refine ⟨p-b,?_,by rw [map_sub,hb',sub_zero]⟩
    intro i hi
    by_cases h : i = m
    · subst i; rw [map_sub,he,sub_self]
    exact (hp.sub hb) i (by omega)
  · rintro ⟨a,ha,ha'⟩ i
    by_cases he : i = m
    · subst i
      exact ⟨p-a,hp.sub (ha.mono (by omega)),by rw [map_sub,ha',sub_self],by
        rw [map_sub,ha _ (by omega),sub_zero]
        exact hh.weightedHomogeneousComponent_same.symm⟩
    exact ⟨0,fun _ _ => map_zero _,map_zero _,(map_zero _).trans
      (hh.weightedHomogeneousComponent_ne _ he).symm⟩

theorem class_eq (hp : Below w p m) (hq : Below w q m) :
    proj w π (piece w m p) = proj w π (piece w m q) ↔ Filtered w π (m-1) (π p - π q) := by
  simpa only [map_sub,sub_eq_zero] using class_zero (π := π) (hp.sub hq)

theorem relation (hp : Below w p m) (he : π p = 0) : proj w π (piece w m p) = 0 :=
  (class_zero hp).mpr ⟨0,fun _ _ => map_zero _,(map_zero _).trans he.symm⟩

theorem decompose (w : σ → ℤ) (π : Poly σ →ₐ[ℂ] A) (p : Poly σ) :
    ∑ i ∈ levels w p, proj w π (piece w i p) = proj w π p := by
  rw [← map_sum,split]

theorem project (he : proj w π p = proj w π q) (m : ℤ) :
    proj w π (piece w m p) = proj w π (piece w m q) := by
  have h : Initial w π (p-q) := (eq_zero _ _ _).mp (by rw [map_sub,he,sub_self])
  obtain ⟨a,ha,ha',e⟩ := h m
  have := relation ha ha'
  rwa [e,map_sub,map_sub,sub_eq_zero] at this

theorem lower (hp : Below w p m) : Below w (p-piece w m p) (m-1) := by
  intro i hi
  by_cases e : i = m
  · subst i
    rw [map_sub,show piece w m (piece w m p) = _ from
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _).weightedHomogeneousComponent_same,
      sub_self]
  exact (hp.sub (below_hom (weightedHomogeneousComponent_isWeightedHomogeneous _ _)))
    i (by omega)

theorem product (hp : Below w p m) (hq : Below w q n) :
    piece w (m+n) (p*q) = piece w m p * piece w n q := by
  have h := (hp.mul (lower hq)) (m+n) (by omega)
  rw [mul_sub,map_sub,sub_eq_zero] at h
  rw [h,piece_mul (weightedHomogeneousComponent_isWeightedHomogeneous _ _),add_sub_cancel_right]

end Torus.Graded
