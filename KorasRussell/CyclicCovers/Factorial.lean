module

public import KorasRussell.CyclicCovers.Units
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Universal factoriality after polynomial base change

For a coprime cusp, every nonzero polynomial in one parameter defines a
factorial cover over an algebraically closed field. The global units are
the nonzero constants, and every parameter fibre is integral. These
conclusions persist after adjoining any finite number of free variables.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K : Type*} [Field K] {p q d : ℕ} {Q : K[X]}

/-- The complement of the zero locus of `Q` is the corresponding open
set of affine three-space, compatibly with the coordinates `u, z, t`. -/
def localizationEquiv (p q d : ℕ) (hQ : Q ≠ 0) :
    Localization.Away (axis p q d Q Q) ≃ₐ[Axes K]
      Localization.Away (parameterMap K Q) := by
  have := localized p q d hQ (Localization.Away (axis p q d Q Q))
  exact IsLocalization.algEquiv (Submonoid.powers (parameterMap K Q)) _ _

/-- Unique factorization before adding the independent variables. -/
theorem factorial [IsAlgClosed K] (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (hQ : Q ≠ 0) : UniqueFactorizationMonoid (Coordinate p q d Q) := by
  have := domain q d hp hQ
  refine nagata_polynomial (axis p q d Q) (axis_injective p q d hQ)
    (fun α ↦ fibre_prime α hp hc hd hQ) Q hQ ?_
  intro S _ _ _
  let f := (algebraMap (Coordinate p q d Q) S).comp
    (algebraMap (Axes K) (Coordinate p q d Q))
  let : Algebra (Axes K) S := f.toAlgebra
  have : IsScalarTower (Axes K) (Coordinate p q d Q) S :=
    IsScalarTower.of_algebraMap_eq' rfl
  have := localized p q d hQ S
  exact UniqueFactorizationMonoid.of_isLocalization (Submonoid.powers (parameterMap K Q)) S

/-- Factoriality, the complete unit group, and primality of all the
parameter fibres. This includes arbitrary repeated roots of `Q`. -/
theorem universal_factoriality [IsAlgClosed K] (p q d : ℕ) (Q : K[X]) (k : ℕ)
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) (hQ : Q ≠ 0) :
    IsDomain (Stabilized p q d Q k) ∧
    UniqueFactorizationMonoid (Stabilized p q d Q k) ∧
    (∀ a : Stabilized p q d Q k, IsUnit a ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap K (Stabilized p q d Q k) c = a) ∧
    ∀ α : K, Prime (u p q d Q k - algebraMap K (Stabilized p q d Q k) α) := by
  have := domain q d hp hQ
  have := factorial hp hc hd hQ
  refine ⟨inferInstance, inferInstance, fun a ↦ ?_, fun α ↦ ?_⟩
  · constructor
    · intro ha
      obtain ⟨r, hr, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp ha
      obtain ⟨c, hc, rfl⟩ := (scalar_units hp hc hd hQ r).mp hr
      exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact (isUnit_iff_ne_zero.mpr hc).map _
  · have H := (MvPolynomial.prime_C_iff (Fin k)).mpr (fibre_prime α hp hc hd hQ)
    rw [map_sub, map_sub] at H
    exact H

end KorasRussell.PolynomialCover
