module

public import KorasRussell.RelativeCancellation.Homogeneous

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import KorasRussell.RelativeCancellation.Model

@[expose] public section
namespace KorasRussell.Results

open MvPolynomial Relative.Model

universe u

/-- Global cancellation over the homogeneous marked pair for arbitrary
m,r ≥ 2 and any number of free variables. -/
theorem homogeneousCancellation :
  ∀ {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    (m r n : ℕ), 2 ≤ m → 2 ≤ r →
    ∀ (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
      (a b : A), e (C (u k m)) = C a →
      e (C (v m Polynomial.X (X 0 ^ (r-1)))) = C b →
    ∃ φ : Three k ≃ₐ[k] A, φ (u k m) = a ∧ φ (v m Polynomial.X (X 0 ^ (r-1))) = b :=
  @KorasRussell.Relative.homogeneousCancellation

end KorasRussell.Results
