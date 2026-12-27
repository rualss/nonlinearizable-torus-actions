module

public import KorasRussell.RelativeCancellation.MonomialResidue

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import KorasRussell.RelativeCancellation.Model
public import KorasRussell.Derivations.Definitions

/-! Marked cancellation with a monomial residue and the resulting slice conjugacy. -/

@[expose] public section
namespace KorasRussell.Results

open MvPolynomial Relative.Model

universe u

/-- F(U)=U and P=XG with P(X,0)=X^r. Both marked functions are preserved. -/
theorem monomialResidue :
  ∀ {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing A] [Algebra k A]
    (m r n : ℕ), 2 ≤ m → 2 ≤ r → ∀ G : Plane k,
    aeval ![Polynomial.X, (0 : Polynomial k)] G = Polynomial.X^(r-1) →
    ∀ (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
      (a b : A), e (C (u k m)) = C a → e (C (v m Polynomial.X G)) = C b →
    ∃ φ : Three k ≃ₐ[k] A, φ (u k m) = a ∧ φ (v m Polynomial.X G) = b :=
  @KorasRussell.Relative.monomialResidue.{u}

/-- An arbitrary global slice gives a marked polynomial conjugacy in the
one-variable extension, as long as both invariant equations hold. -/
theorem monomialSlice :
  ∀ {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] (m r : ℕ), 2 ≤ m → 2 ≤ r →
    ∀ G : Plane k, aeval ![Polynomial.X, (0 : Polynomial k)] G = Polynomial.X^(r-1) →
    ∀ (D : Derivation k (Polynomial (Three k)) (Polynomial (Three k))) (s : Polynomial (Three k)),
      LND.LocallyNilpotent D → D s = 1 → D (Polynomial.C (u k m)) = 0 →
      D (Polynomial.C (v m Polynomial.X G)) = 0 →
    ∃ φ : Polynomial (Three k) ≃ₐ[k] Polynomial (Three k),
      φ Polynomial.X = s ∧ φ (Polynomial.C (u k m)) = Polynomial.C (u k m) ∧
      φ (Polynomial.C (v m Polynomial.X G)) = Polynomial.C (v m Polynomial.X G) ∧
      ∀ p, D (φ p) = φ (Polynomial.derivative p) :=
  @KorasRussell.Relative.monomialSlice.{u}

end KorasRussell.Results
