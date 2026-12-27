module

public import KorasRussell.Discriminant.Splitting

public import KorasRussell.Discriminant.Definitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Double cover splitting and primitive discriminants -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.Discriminant

namespace KorasRussell.Results

/-- For a fixed translate, there is at most one split prime divisor up
to associates. Splitting is equivalent to an integral norm equation and
forces both an even degree and a square leading coefficient. -/
theorem doubleSplitting :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]),
      e (marked K p q d k) = g → 0 < g.natDegree →
      ∀ α : K, let P := g - algebraMap K T[X] α
        (∀ f : T, Prime f → (SquareMod P f ↔ NormSolution K P f)) ∧
        (∀ f : T, Prime f → SquareMod P f → Even g.natDegree ∧ IsSquare g.leadingCoeff) ∧
        (∀ f r : T, Prime f → Prime r → SquareMod P f → SquareMod P r → Associated f r) ∧
        (Pell P ↔ ∃ f : T, Prime f ∧ SquareMod P f) :=
  @KorasRussell.Discriminant.double_splitting

/-- In the square-leading quadratic case, the unique split divisor is
exactly the primitive discriminant. -/
theorem quadraticSplitting :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (A c b D A₀ c₀ : T), A ≠ 0 →
      e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b →
      A = D * A₀ → c = D * c₀ → IsRelPrime A₀ c₀ →
      ∀ (α : K) (f : T), Prime f →
        (SquareMod (e (marked K p q d k) - algebraMap K T[X] α) f ↔
          Associated f (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))) :=
  @KorasRussell.Discriminant.quadratic_splitting

end KorasRussell.Results
