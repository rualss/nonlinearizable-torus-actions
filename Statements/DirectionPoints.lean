module

public import KorasRussell.Derivations.Directions.Interpretation

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import KorasRussell.Derivations.Directions.Definitions

/-! Interpretation over fields and the obstruction for the deformation. -/

@[expose] public section
namespace KorasRussell.Results

open LND LND.Directions MvPolynomial

/-- All other projective charts of the family are empty. -/
theorem familyOtherCharts :
  ∀ {R : Type*} [CommRing R] (τ : R), IsUnit (2 : R) → ∀ i : Fin 4, i ≠ 1 →
    equations (family τ) ⊔ Ideal.span {X i - 1} = ⊤ :=
  @KorasRussell.LND.Directions.familyOtherCharts

/-- All other projective charts of the second example are empty. -/
theorem fixedOtherCharts :
  ∀ (R : Type*) [CommRing R], IsUnit (2 : R) → ∀ i : Fin 4, i ≠ 3 →
    equations (fixedFourth R) ⊔ Ideal.span {X i - 1} = ⊤ :=
  @KorasRussell.LND.Directions.fixedOtherCharts

/-- Any unimodular direction satisfying the family forces τ to vanish in the
coefficient ring itself, including when that ring has nilpotents. -/
theorem familyObstruction :
  ∀ {R : Type*} [CommRing R] (τ : R), IsUnit (2 : R) → ∀ v w : Fin 4 → R,
    (∑ i, v i * w i) = 1 →
    (∀ i j l, minor (family τ) (direction v) i j l = 0) → τ = 0 :=
  @KorasRussell.LND.Directions.familyObstruction

/-- Over fields the equations have the intended common-invariant meaning. -/
theorem directionsCriterion :
  ∀ {k : Type*} [Field k] [CharZero k] (D : VectorField k),
    LocallyNilpotent D → D ≠ 0 → ∀ v : Fin 4 → k, v ≠ 0 →
    ((∀ i j l, minor D (direction v) i j l = 0) ↔
      ∃ x : Fin 2 → common D (direction v), AlgebraicIndependent k x) :=
  @KorasRussell.LND.Directions.directionsCriterion

/-- A polynomial kernel with no admissible constant direction. -/
theorem noDirections :
  ∀ (k : Type*) [Field k] [CharZero k],
    ∃ D : VectorField k, LocallyNilpotent D ∧ D (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) k ≃ₐ[k] constants D) ∧
      ∀ v : Fin 4 → k, v ≠ 0 → ¬∃ x : Fin 2 → common D (direction v), AlgebraicIndependent k x :=
  @KorasRussell.LND.Directions.noDirections

/-- A polynomial kernel whose only admissible direction is the fourth coordinate axis. -/
theorem oneDirection :
  ∀ (k : Type*) [Field k] [CharZero k],
    ∃ D : VectorField k, LocallyNilpotent D ∧ D (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) k ≃ₐ[k] constants D) ∧
      ∀ v : Fin 4 → k, v ≠ 0 →
        ((∃ x : Fin 2 → common D (direction v), AlgebraicIndependent k x) ↔
          v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) :=
  @KorasRussell.LND.Directions.oneDirection

end KorasRussell.Results
