module

public import KorasRussell.RelativeCancellation.OpenCancellation

public import KorasRussell.RelativeCancellation.Model

/-! Specifications for the common pair and relative cancellation on the open chart. -/

@[expose] public section
namespace KorasRussell.Results

open MvPolynomial Relative.Model

universe u

/-- The formula defines the actual polynomial quotient by x. -/
theorem polynomialPair :
  ∀ {k : Type*} [CommRing k] (m : ℕ) (F : Polynomial k) (G : Plane k),
    (X 0 : Three k) * v m F G =
      s m F G ^ m + u k m * Polynomial.aeval (u k m) F ^ m :=
  @KorasRussell.Relative.Model.polynomialPair

/-- The open part is a polynomial line over the marked plane. -/
theorem pairChart :
  ∀ {k : Type*} [CommRing k] (m : ℕ) (F : Polynomial k) (G : Plane k),
    ∃ e : Polynomial (OpenBase F) ≃ₐ[k] OpenThree m F G,
      e (Polynomial.C (algebraMap (Plane k) _ (X 0))) = algebraMap (Three k) _ (u k m) ∧
      e (Polynomial.C (algebraMap (Plane k) _ (X 1))) = algebraMap (Three k) _ (v m F G) ∧
      e Polynomial.X = algebraMap (Three k) _ (s m F G) :=
  @KorasRussell.Relative.Model.pairChart

/-- After the indicated localization every second base admitting the marked
common pair is a polynomial line over the same marked plane. -/
theorem openCancellation :
  ∀ {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (m : ℕ) (F : Polynomial k) (G : Plane k), F ≠ 0 →
    ∀ (n : ℕ) (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
      (a b : A), e (C (u k m)) = C a → e (C (v m F G)) = C b →
    ∃ φ : Polynomial (OpenBase F) ≃ₐ[k] Localization.Away (Polynomial.aeval a F * b),
      φ (Polynomial.C (algebraMap (Plane k) _ (X 0))) = algebraMap A _ a ∧
      φ (Polynomial.C (algebraMap (Plane k) _ (X 1))) = algebraMap A _ b :=
  @KorasRussell.Relative.Model.openCancellation

end KorasRussell.Results
