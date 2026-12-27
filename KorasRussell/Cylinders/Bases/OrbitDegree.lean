module

public import KorasRussell.Derivations.Flow
public import Mathlib.Tactic.LinearCombination

/-!
# Degree along a locally nilpotent derivation

This is ordinary polynomial degree along the exponential trajectory.
In particular, no fraction field of invariants is needed for the argument.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.LND

namespace KorasRussell.Bases

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A} (hn : LocallyNilpotent D)

/-- The degree of the trajectory polynomial, with the convention that zero has degree zero. -/
def orbitDegree (a : A) : ℕ := (hn.flow a).natDegree

namespace orbitDegree

variable {a b c : A}

theorem eq_zero : orbitDegree hn a = 0 ↔ D a = 0 := hn.natDegree_flow_eq_zero

theorem derivative_lt (ha : D a ≠ 0) : orbitDegree hn (D a) < orbitDegree hn a := by
  unfold orbitDegree
  rw [← hn.derivative_flow]
  exact natDegree_derivative_lt (hn.natDegree_flow_eq_zero.not.mpr ha)

theorem triangle (h : a+b+c = 0) :
    orbitDegree hn a ≤ max (orbitDegree hn b) (orbitDegree hn c) := by
  have he : a = -(b+c) := by linear_combination h
  unfold orbitDegree
  rw [he, map_neg, map_add, natDegree_neg]
  exact natDegree_add_le _ _

/-- At the orbit degree, the iterate is nonzero and invariant. -/
theorem last (ha : a ≠ 0) :
    D^[orbitDegree hn a] a ≠ 0 ∧ D (D^[orbitDegree hn a] a) = 0 := by
  have : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree k A
  constructor
  · rw [← hn.flow_coeff, orbitDegree, coeff_natDegree]
    intro hz
    exact (leadingCoeff_ne_zero.mpr (hn.flow_eq_zero.not.mpr ha))
      (nsmul_right_injective (Nat.factorial_ne_zero _) (hz.trans (smul_zero _).symm))
  · rw [← Function.iterate_succ_apply' D, ← hn.flow_coeff, orbitDegree,
      coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), smul_zero]

/-- An invariant sum with pairwise distinct trajectory degrees can contain
only degree-zero summands. -/
theorem sum_invariant {ι : Type*} {s : Finset ι} {f : ι → A}
    (hne : ∀ i ∈ s, f i ≠ 0)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, orbitDegree hn (f i) = orbitDegree hn (f j) → i = j)
    (h : D (∑ i ∈ s, f i) = 0) : ∀ i ∈ s, orbitDegree hn (f i) = 0 := by
  intro i hi
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image s (fun a => orbitDegree hn (f a)) ⟨i,hi⟩
  suffices orbitDegree hn (f j) = 0 from Nat.eq_zero_of_le_zero ((hmax i hi).trans_eq this)
  by_contra hnz
  have hsum := congrArg (fun P : A[X] => P.coeff (orbitDegree hn (f j))) (hn.flow_constant h)
  rw [map_sum, finsetSum_coeff, coeff_C_of_ne_zero hnz, Finset.sum_eq_single_of_mem j hj] at hsum
  · apply (leadingCoeff_ne_zero.mpr (hn.flow_eq_zero.not.mpr (hne j hj)))
    exact (coeff_natDegree (p := hn.flow (f j))).symm.trans hsum
  · intro l hl hlj
    apply coeff_eq_zero_of_natDegree_lt
    exact lt_of_le_of_ne (hmax l hl) (fun he => hlj (hinj l hl j hj he))

variable [IsDomain A]

theorem mul (ha : a ≠ 0) (hb : b ≠ 0) :
    orbitDegree hn (a*b) = orbitDegree hn a + orbitDegree hn b := by
  unfold orbitDegree
  rw [map_mul, natDegree_mul (hn.flow_eq_zero.not.mpr ha) (hn.flow_eq_zero.not.mpr hb)]

theorem pow (a : A) (n : ℕ) : orbitDegree hn (a^n) = n * orbitDegree hn a := by
  unfold orbitDegree
  rw [map_pow, natDegree_pow]

theorem le_of_dvd (h : a ∣ b) (hb : b ≠ 0) : orbitDegree hn a ≤ orbitDegree hn b :=
  natDegree_le_of_dvd (map_dvd _ h) (hn.flow_eq_zero.not.mpr hb)

end orbitDegree
end KorasRussell.Bases
