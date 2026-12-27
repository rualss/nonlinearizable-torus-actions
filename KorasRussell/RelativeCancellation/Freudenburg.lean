module

public import KorasRussell.RelativeCancellation.MonomialResidue

/-!
# A marked conjugacy for the Freudenburg pair

An arbitrary locally nilpotent derivation with a slice fixing these two
explicit elements is conjugate to translation by an automorphism that
fixes the elements and sends the stabilizing indeterminate to the slice.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

theorem freudenburgSlice (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    let R := MvPolynomial (Fin 3) k
    let u : R := X 0 * X 2 - X 1^2
    let v : R := X 2*u^2 + 2*X 0^2*X 1*u + X 0^5
    ∀ (D : Derivation k (Polynomial R) (Polynomial R)) (s : Polynomial R),
      (∀ a, ∃ n : ℕ, D^[n] a = 0) → D s = 1 → D (Polynomial.C u) = 0 →
      D (Polynomial.C v) = 0 →
    ∃ φ : Polynomial R ≃ₐ[k] Polynomial R,
      φ Polynomial.X = s ∧ φ (Polynomial.C u) = Polynomial.C u ∧
      φ (Polynomial.C v) = Polynomial.C v ∧
      ∀ p, D (φ p) = φ (Polynomial.derivative p) := by
  intro R u v D s hn hs hu hv
  let G : Model.Plane k := X 0^2
  have he : Model.v 2 Polynomial.X G = v := by
    apply mul_left_cancel₀ (X_ne_zero 0)
    rw [Model.polynomialPair]
    unfold v G u Model.s Model.middle Model.u Model.first
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Polynomial.aeval_X]
    ring
  rw [← he] at hv ⊢
  exact monomialSlice 2 3 (by decide) (by decide) G
    (by rw [show G = X 0^2 from rfl, map_pow, aeval_X]; rfl) D s hn hs hu hv

end KorasRussell.Relative
