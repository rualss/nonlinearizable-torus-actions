module

public import KorasRussell.Cylinders.Transcendence
public import KorasRussell.CyclicCovers.Jacobian
public import KorasRussell.Gluing.Polynomial

/-! # Finite-order gluing, dimensions and the special fibre -/

public section
namespace KorasRussell.Results

open MvPolynomial Gluing

theorem glue :
  ∀ {R : Type*} [CommRing R] {n : ℕ} {k : Type*} [Field k] {s : ℕ} {x : Poly s k} {t : R}
    [Algebra k R], x ≠ 0 → ¬IsUnit x → IsLeftRegular (C t : Poly n R) →
    ∀ f : Poly s k →ₐ[k] Poly n R, f x = C t →
    (∀ a, C t ∣ f a - C (eval 0 (f a))) →
    Closed (C x) (eval₂Hom f.toRingHom (X : Fin n → Poly n R)) →
    ∀ u : Fin n → Poly n R, Covers (C t) (eval₂Hom f.toRingHom u) →
    ∃ e : Poly n (Poly s k) ≃ₐ[k] Poly n R, e (C x) = C t ∧
      ∀ a, C t ∣ e (C a) - f a := by
  intro R _ n k _ s x t _ hx hu ht f he h hc u ho
  exact glue_polynomial hx hu ht f he h hc u ho

open Matrix ComplexityTwo.Projective in
theorem lattice :
  ∀ {n : ℕ} {k : Type*} [Field k] {s : ℕ} {x : MvPolynomial (Fin s) k},
    x ≠ 0 → ¬ IsUnit x → ∀ (m : ℕ) (J U D : Mat n (MvPolynomial (Fin s) k)),
    J * U = x^m • D → (Ideal.Quotient.mk (Ideal.span {x})).mapMatrix D = 1 →
    ∃ P W : Mat n (MvPolynomial (Fin s) k), J * P = x^m • W ∧
    (∀ y, ∃ z, P *ᵥ z = x^m • y) ∧ ∀ y, ∃ z, reduce x n (W *ᵥ z) = reduce x n y :=
  @polynomial_lattice

open PolynomialCover in
theorem fibreJacobian :
  ∀ (K : Type*) [Field K] [CharZero K] (p q d k : ℕ), 2 ≤ p → 2 ≤ q → 0 < d →
    (fibreJacobian K p q d k).radical = specialLocus K p q d k :=
  @PolynomialCover.fibreJacobian_radical

theorem kr_trdeg :
  ∀ (k : Type*) [Field k] (p q d : ℕ), 0 < p → Algebra.trdeg k (KR k p q d) = 3 :=
  @KorasRussell.kr_trdeg

theorem cylinder_trdeg :
  ∀ (k : Type*) [Field k] (p q d : ℕ), 0 < p → Algebra.trdeg k (Polynomial (KR k p q d)) = 4 :=
  @KorasRussell.cylinder_trdeg

end KorasRussell.Results
