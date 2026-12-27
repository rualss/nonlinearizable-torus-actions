module

public import KorasRussell.Cylinders.Bases.Boundary
public import KorasRussell.Cylinders.Stabilization

/-!
# Nonpolynomiality of the unstabilized hypersurface

Every variable in a polynomial algebra with at least two variables is
fixed by some nonzero locally nilpotent derivation. On the hypersurface
all such invariants belong to a proper subalgebra. This also separates
the zero stabilization level from the positive levels.
-/

@[expose] public section
noncomputable section

namespace KorasRussell

open MvPolynomial LND

namespace Bases

variable {k A σ : Type*} [CommRing k] [CommRing A] [Algebra k A]

theorem partial_nilpotent (k : Type*) [CommRing k] (i : σ) :
    LocallyNilpotent (pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)) := by
  intro p
  let D := (pderiv i : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
  change Killed D p
  induction p using MvPolynomial.induction_on with
  | C c => exact Killed.of_derivative_zero pderiv_C
  | add p q hp hq => exact hp.add hq
  | mul_X p j hp =>
    apply hp.mul
    by_cases h : j = i
    · subst j
      apply Killed.of_apply
      rw [show D (X i) = 1 from pderiv_X_self _]
      exact Killed.of_derivative_zero D.map_one_eq_zero
    · exact Killed.of_derivative_zero (pderiv_X_of_ne h)

theorem polynomial_invariant [Nontrivial k] [Nontrivial σ]
    (e : MvPolynomial σ k ≃ₐ[k] A) (i : σ) :
    ∃ D : Derivation k A A, D ≠ 0 ∧ LocallyNilpotent D ∧ D (e (X i)) = 0 := by
  obtain ⟨j, hj⟩ := exists_ne i
  let δ := (pderiv j : Derivation k (MvPolynomial σ k) (MvPolynomial σ k))
  have hz : ∀ a, e a = 0 → e (δ a) = 0 := by
    intro a ha
    rw [(map_eq_zero_iff e e.injective).mp ha, map_zero, map_zero]
  let D := Derivation.liftOfSurjective e.surjective (d := δ) hz
  have he (p) : D (e p) = e (δ p) := Derivation.liftOfSurjective_apply e.surjective hz p
  refine ⟨D, ?_, ?_, by rw [he, show δ (X i) = 0 from pderiv_X_of_ne hj.symm, map_zero]⟩
  · intro h
    have H := he (X j)
    rw [h, show δ (X j) = 1 from pderiv_X_self _] at H
    exact one_ne_zero (e.injective (H.symm.trans (map_zero e).symm))
  · intro a
    obtain ⟨p, rfl⟩ := e.surjective a
    obtain ⟨n, hn⟩ := partial_nilpotent k j p
    have hs : Function.Semiconj e δ D := fun p => (he p).symm
    exact ⟨n, by rw [← hs.iterate_right n p, show δ^[n] p = 0 from hn, map_zero]⟩

end Bases

/-- In particular, none of the threefolds in the coprime singular family is
affine three-space. The proof works over every characteristic-zero field. -/
theorem notPolynomial (k : Type*) [Field k] [CharZero k] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (σ : Type*) [Nontrivial σ] :
    ¬ Nonempty (KR k p q d ≃ₐ[k] MvPolynomial σ k) := by
  rintro ⟨e⟩
  have h (i : σ) : Bases.InBase (e.symm (X i)) := by
    obtain ⟨D, hD, hn, hi⟩ := Bases.polynomial_invariant e.symm i
    exact Bases.invariant_of_nonzero hp hq hc hd hD hn hi
  obtain ⟨a, ha, hb⟩ := Bases.boundary_witness (k := k) (p := p)
    (show 0 < d by omega) (show 0 < q by omega)
  apply ha
  clear ha hb
  obtain ⟨f, rfl⟩ := e.symm.surjective a
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show e.symm (C c) = algebraMap k _ c from e.symm.commutes c]
    exact Bases.InBase.scalar _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (h i)

theorem notPolynomialAtZero (k : Type*) [Field k] [CharZero k] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) :
    ¬ PolynomialAt k (KR k p q d) 0 := by
  rintro ⟨e⟩
  let f := (MvPolynomial.isEmptyAlgEquiv (KR k p q d) (Fin 0)).restrictScalars k
  exact notPolynomial k p q d hp hq hc hd (Fin 3) ⟨f.symm.trans e⟩

/-- Equality of the complete sets of stabilization levels, including zero.
The bound at any particular positive level is a separate assertion. -/
theorem stabilizationLevels (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e) :
    {m : ℕ | PolynomialAt k (KR k p q d) m} =
    {m : ℕ | PolynomialAt k (KR k p q e) m} ∧
      0 ∉ {m : ℕ | PolynomialAt k (KR k p q d) m} := by
  have h₀ := notPolynomialAtZero k p q d hp hq hc hd
  refine ⟨?_, h₀⟩
  ext m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [h₀, notPolynomialAtZero k p q e hp hq hc he]
  exact polynomialAt_iff k p q d e (by omega) (by omega) hd he m hm

end KorasRussell
