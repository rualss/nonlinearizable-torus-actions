module

public import KorasRussell.Discriminant.Pencil

public import KorasRussell.CyclicCovers.Pullback
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Divisibility.Basic

/-! # The primitive discriminant of a quadratic presentation -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Results

/-- Discriminant, §1, Theorem 1. The factorization by `D` is primitive,
so `D` is a greatest common divisor up to a unit. -/
theorem primitiveDiscriminant :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (A c b D A₀ c₀ : T), A ≠ 0 →
      e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b →
      A = D * A₀ → c = D * c₀ → IsRelPrime A₀ c₀ →
      ∀ α : K, Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α)) :=
  @KorasRussell.Discriminant.primitive_discriminant

/-- Existence of the normalized factors and the primality conclusion
for the whole pencil, with the universal divisibility property of `D`. -/
theorem discriminantPencil :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (A c b : T), A ≠ 0 →
      e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b →
      ∃ D A₀ c₀ : T, A = D * A₀ ∧ c = D * c₀ ∧
        (∀ r : T, r ∣ A → r ∣ c → r ∣ D) ∧ IsRelPrime A₀ c₀ ∧
        (∀ α : K, Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))) ∧
        ∀ α β : K, α ≠ β →
          IsRelPrime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))
            (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T β)) :=
  @KorasRussell.Discriminant.discriminant_pencil

end KorasRussell.Results
