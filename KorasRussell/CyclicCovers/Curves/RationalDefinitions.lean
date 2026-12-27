module

public import KorasRussell.CyclicCovers.Pullback
public import Mathlib.Tactic.Ring

/-! # Coordinates and substitution on the generic marked fibre -/

@[expose] public section

noncomputable section

open MvPolynomial

namespace KorasRussell.PolynomialCover.Curves

abbrev Vars (n : ℕ) := Fin 2 ⊕ Fin n

variable {K k : Type*} [Field K] [Field k] [Algebra K k] (p q d n : ℕ)

def coordinates (K : Type*) [Field K] (p q d n : ℕ) : Vars n → Base K p q d n :=
  Sum.elim ![C (KR.z K p q d), C (KR.t K p q d)] X

/-- Elimination of y on any nonzero fibre of the marked coordinate. -/
def substitute (K : Type*) [Field K] [Algebra K k] {τ : k} (hτ : τ ≠ 0) :
    Base K p q d n →ₐ[K] MvPolynomial (Vars n) k :=
  let Z : MvPolynomial (Vars n) k := X (Sum.inl 0)
  let U : MvPolynomial (Vars n) k := X (Sum.inl 1)
  let Y := C (τ⁻¹ ^ d) * (-(C τ + Z ^ p + U ^ q))
  aevalTower (KR.lift K p q d (C τ) Y Z U (by
    unfold Y
    rw [← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hτ,
      one_pow, map_one, one_mul]
    ring)) (fun i ↦ X (Sum.inr i))

end KorasRussell.PolynomialCover.Curves
