module

public import KorasRussell.RelativeCancellation.Line

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Independent statements of relative cancellation in dimension one. -/

@[expose] public section
namespace KorasRussell.Results

open MvPolynomial

universe u

section
variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]

/-- A relatively one-dimensional factorially closed subalgebra. -/
theorem closedLine :
  ∀ {σ : Type*} (A : Subalgebra R (MvPolynomial σ R)), Algebra.trdeg R A = 1 →
    (∀ x y : MvPolynomial σ R, x*y ≠ 0 → x*y ∈ A → x ∈ A ∧ y ∈ A) →
    ∃ t : A, Function.Bijective (Polynomial.aeval (R := R) t) :=
  (@KorasRussell.Relative.closedLine R _ _ _ _)

end

section
variable {R A : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]
    [CommRing A] [Algebra R A]

/-- Stable polynomiality of relative dimension one implies polynomiality. -/
theorem cancelLine :
  ∀ (n : ℕ),
    Nonempty (MvPolynomial (Fin n) A ≃ₐ[R] MvPolynomial (Fin (n+1)) R) →
    Nonempty (Polynomial R ≃ₐ[R] A) :=
  (@KorasRussell.Relative.cancelLine R A _ _ _ _ _ _)

end

end KorasRussell.Results
