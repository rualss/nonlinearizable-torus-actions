module

public import KorasRussell.Stabilization.Elimination

public import KorasRussell.Basic.CoordinateRing
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# One-variable cylinder isomorphisms

The displayed existential includes preservation of the specified base coordinate.
The two additional hypotheses often imposed on the cusp, coprimality and singularity,
are unnecessary for this isomorphism.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Results

/-- The asserted isomorphism of one-variable cylinders over the marked x-axis. -/
theorem cylinders :
  ∀ (k : Type*) [Field k] [CharZero k] (p q d e : ℕ),
    0 < p → 0 < q → 2 ≤ d → 2 ≤ e →
    ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial (KR k p q e),
      φ (Polynomial.C (KR.x k p q d)) = Polynomial.C (KR.x k p q e) :=
  @cylinderEquivExists

theorem levels :
    ∀ (k : Type*) [Field k] [CharZero k] (p q d e : ℕ),
      0 < p → 0 < q → 2 ≤ d → 2 ≤ e →
        {m : ℕ | 0 < m ∧ PolynomialAt k (KR k p q d) m} =
        {m : ℕ | 0 < m ∧ PolynomialAt k (KR k p q e) m} :=
  @positiveLevels

theorem elimination :
    ∀ (k : Type*) [CommRing k] (p d : ℕ),
      ∃ e : KR k p 1 d ≃ₐ[k] MvPolynomial (Fin 3) k, e (KR.t k p 1 d) = axisPolynomial k p d :=
  fun k _ p d => ⟨KR.exponentOne k p d, KR.exponentOne_t k p d⟩

end KorasRussell.Results
