module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.NormNum
public import KorasRussell.RelativeCancellation.Gradient

/-!
# Choosing a primitive element of least degree

The ambient ring is a polynomial algebra over a factorial rational algebra.
Two minimizations are needed. First minimize positive total degree in the
subalgebra, then remove nonunit scalar divisors.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

variable {R : Type*} [CommRing R] {σ : Type*} {A : Subalgebra R (MvPolynomial σ R)}

/-- Both factors of a nonzero product belonging to A already belong to A. -/
def FactorClosed (A : Subalgebra R (MvPolynomial σ R)) : Prop :=
  ∀ x y : MvPolynomial σ R, x*y ≠ 0 → x*y ∈ A → x ∈ A ∧ y ∈ A

/-- Conditions on the chosen nonconstant element of A. -/
structure LeastElement (A : Subalgebra R (MvPolynomial σ R)) (p : MvPolynomial σ R) : Prop where
  mem : p ∈ A
  pos : 0 < p.totalDegree
  normalized : p.coeff 0 = 0
  minimal : ∀ q ∈ A, 0 < q.totalDegree → p.totalDegree ≤ q.totalDegree
  primitive : ∀ r : R, C r ∣ p → IsUnit (C r : MvPolynomial σ R)

variable [IsDomain R]

theorem exists_nonconstant (hA : Algebra.trdeg R A = 1) :
    ∃ x ∈ A, 0 < x.totalDegree := by
  by_contra! h
  have hh : Algebra.IsAlgebraic R A := by
    constructor
    intro x
    have hc : x = algebraMap R A ((x : MvPolynomial σ R).coeff 0) := by
      apply Subtype.ext
      exact totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero (h _ x.property))
    rw [hc]
    exact isAlgebraic_algebraMap _
  exact zero_ne_one (trdeg_eq_zero.symm.trans hA)

theorem no_pair (hA : Algebra.trdeg R A = 1) {x y : MvPolynomial σ R} (hx : x ∈ A)
    (hy : y ∈ A) : ¬ AlgebraicIndependent R ![x,y] := by
  let v : Fin 2 → A := ![⟨x,hx⟩,⟨y,hy⟩]
  have hv : A.val ∘ v = ![x,y] := by funext i; fin_cases i <;> rfl
  rw [← hv, A.val.algebraicIndependent_iff Subtype.val_injective]
  intro hi
  have hh := hi.lift_cardinalMk_le_trdeg
  rw [hA] at hh
  norm_num at hh

theorem leastElement [UniqueFactorizationMonoid R] (hA : Algebra.trdeg R A = 1)
    (hclosed : FactorClosed A) : ∃ p, LeastElement A p := by
  classical
  let P (n : ℕ) := ∃ x ∈ A, 0 < x.totalDegree ∧ x.totalDegree = n
  obtain ⟨x, hx, hp⟩ := exists_nonconstant hA
  have he : ∃ n, P n := ⟨_, x, hx, hp, rfl⟩
  let S : Set (MvPolynomial σ R) :=
    {q | q ∈ A ∧ 0 < q.totalDegree ∧ q.totalDegree = Nat.find he ∧ q.coeff 0 = 0}
  have hs : S.Nonempty := by
    obtain ⟨y, hy, hpos, hdeg⟩ := Nat.find_spec he
    let q := y - C (y.coeff 0)
    have hq : q ∈ A := A.sub_mem hy (A.algebraMap_mem _)
    have h0 : q.coeff 0 = 0 := by simp [q]
    have hqpos : 0 < q.totalDegree := by
      by_contra! h
      have hh := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
      rw [h0, map_zero] at hh
      exact hpos.ne' (totalDegree_eq_zero_iff_eq_C.mpr (sub_eq_zero.mp hh))
    have hle : q.totalDegree ≤ Nat.find he := (totalDegree_sub_C_le _ _).trans_eq hdeg
    exact ⟨q,hq,hqpos,hle.antisymm (Nat.find_min' he ⟨_,hq,hqpos,rfl⟩),h0⟩
  obtain ⟨p, ⟨hp, hpos, hdeg, h0⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min S hs
  refine ⟨p, hp, hpos, h0, ?_, ?_⟩
  · intro q hq hqpos
    rw [hdeg]
    exact Nat.find_min' he ⟨q, hq, hqpos, rfl⟩
  intro r hr
  obtain ⟨q, hq⟩ := hr
  have hn : C r * q ≠ 0 := by
    rw [← hq]
    exact fun h => hpos.ne' (h ▸ totalDegree_zero)
  obtain ⟨hr', hq'⟩ := mul_ne_zero_iff.mp hn
  have hm := (hclosed _ _ hn (hq ▸ hp)).2
  have hh : p.totalDegree = q.totalDegree := by
    rw [hq, totalDegree_mul_of_isDomain hr' hq', totalDegree_C, zero_add]
  have hq0 : q.coeff 0 = 0 := by
    have hc : constantCoeff p = 0 := h0
    rw [hq, map_mul, constantCoeff_C] at hc
    exact (mul_eq_zero.mp hc).resolve_left (fun h => hr' (by rw [h, map_zero]))
  by_contra hu
  exact hmin q ⟨hm, hh ▸ hpos, hh.symm.trans hdeg, hq0⟩
    ⟨hq', C r, hu, hq.trans (mul_comm _ _)⟩

end KorasRussell.Relative
