module

public import KorasRussell.RelativeCancellation.Freudenburg

public import KorasRussell.Derivations.Definitions
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Explicit rank-three example with one stabilizing variable. -/

@[expose] public section
namespace KorasRussell.Results

open MvPolynomial

theorem freudenburgSlice :
  ∀ (k : Type*) [Field k] [CharZero k] [IsAlgClosed k],
    let R := MvPolynomial (Fin 3) k
    let u : R := X 0 * X 2 - X 1^2
    let v : R := X 2*u^2 + 2*X 0^2*X 1*u + X 0^5
    ∀ (D : Derivation k (Polynomial R) (Polynomial R)) (s : Polynomial R),
      (∀ a, ∃ n : ℕ, D^[n] a = 0) → D s = 1 → D (Polynomial.C u) = 0 →
      D (Polynomial.C v) = 0 →
    ∃ φ : Polynomial R ≃ₐ[k] Polynomial R,
      φ Polynomial.X = s ∧ φ (Polynomial.C u) = Polynomial.C u ∧
      φ (Polynomial.C v) = Polynomial.C v ∧
      ∀ p, D (φ p) = φ (Polynomial.derivative p) :=
  @KorasRussell.Relative.freudenburgSlice

end KorasRussell.Results
