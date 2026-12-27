module

public import KorasRussell.CyclicCovers.Verticality

public import KorasRussell.CyclicCovers.SpecialLocus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-! # Specification for verticality in an arbitrary polynomial decomposition -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Results

/-- Contact, §1, Theorem 1. Verticality means that the entire ideal of
the singular locus of the special fibre is extended from the coefficient
ring, so that the closed subscheme is a product with the affine line. -/
theorem lowDegreeVerticality :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 2 ≤ p → p < q → Nat.Coprime p q → 2 ≤ d →
    ∀ e : Base K p q d k ≃ₐ[K] T[X],
      0 < (e (marked K p q d k)).natDegree →
      (e (marked K p q d k)).natDegree ≤ p →
      ((locusIn e).comap C).map C = locusIn e :=
  @KorasRussell.PolynomialCover.low_degree_verticality

/-- If the z-coordinate has first-order tangency along the locus, the
bound increases to the minimum of twice p and q. -/
theorem tangentVerticality :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 2 ≤ p → p < q → Nat.Coprime p q → 2 ≤ d →
    ∀ e : Base K p q d k ≃ₐ[K] T[X],
      0 < (e (marked K p q d k)).natDegree →
      (e (marked K p q d k)).natDegree ≤ min (2 * p) q →
      derivative (e (MvPolynomial.C (KorasRussell.KR.z K p q d))) ∈ locusIn e →
      ((locusIn e).comap C).map C = locusIn e :=
  @KorasRussell.PolynomialCover.tangent_verticality

end KorasRussell.Results
