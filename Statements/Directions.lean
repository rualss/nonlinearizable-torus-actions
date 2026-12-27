module

public import KorasRussell.Derivations.Directions.Interpretation

public import KorasRussell.Derivations.Directions.Definitions

/-! Independent statements for the two explicit direction schemes. -/

@[expose] public section
namespace KorasRussell.Results

open LND LND.Directions MvPolynomial

/-- All ten quadratic monomials at τ = 1. At arbitrary τ the two products
involving b and either b or c acquire one factor of τ. -/
theorem familyIdeal :
  ∀ {R : Type*} [CommRing R] (τ : R), IsUnit (2 : R) →
    equations (family τ) = Ideal.span
      {X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3,
       C τ * X 1 ^ 2, C τ * X 1 * X 2, X 1 * X 3,
       X 2 ^ 2, X 2 * X 3, X 3 ^ 2} :=
  @KorasRussell.LND.Directions.familyIdeal

/-- All quadratic monomials except the square of the fourth coordinate. -/
theorem fixedIdeal :
  ∀ (R : Type*) [CommRing R], IsUnit (2 : R) →
    equations (fixedFourth R) = Ideal.span
      {X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3,
       X 1 ^ 2, X 1 * X 2, X 1 * X 3, X 2 ^ 2, X 2 * X 3} :=
  @KorasRussell.LND.Directions.fixedIdeal

theorem familyPolynomial :
  ∀ {R : Type*} [CommRing R] [HasUniqueDiv R] (τ : R),
    LocallyNilpotent (family τ) ∧ family τ (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) R ≃ₐ[R] constants (family τ)) :=
  @KorasRussell.LND.Directions.familyPolynomial

theorem fixedPolynomial :
  ∀ (R : Type*) [CommRing R] [HasUniqueDiv R],
    LocallyNilpotent (fixedFourth R) ∧ fixedFourth R (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) R ≃ₐ[R] constants (fixedFourth R)) :=
  @KorasRussell.LND.Directions.fixedPolynomial

/-- The projective chart with the second coordinate fixed to one. -/
theorem familyChart :
  ∀ {R : Type*} [CommRing R] (τ : R), IsUnit (2 : R) →
    equations (family τ) ⊔ Ideal.span {X 1 - 1} =
      Ideal.span {X 1 - 1, C τ, X 0, X 3, X 2 ^ 2} :=
  @KorasRussell.LND.Directions.familyChart

/-- The projective chart at the fourth direction. -/
theorem fixedChart :
  ∀ (R : Type*) [CommRing R], IsUnit (2 : R) →
    equations (fixedFourth R) ⊔ Ideal.span {X 3 - 1} =
      Ideal.span {X 3 - 1, X 0, X 1, X 2} :=
  @KorasRussell.LND.Directions.fixedChart

end KorasRussell.Results
