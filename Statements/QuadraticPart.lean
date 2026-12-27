module

public import KorasRussell.CyclicCovers.Curves.QuadraticPart

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.Algebra

/-! # Exact algebraic part for a quadratic marked parameter -/

public section

open Polynomial IntermediateField
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting
open KorasRussell.Discriminant (residue)

namespace KorasRussell.Results

/-- All algebraic elements of the residue function field are accounted
for by one square root, present exactly on the corresponding primitive
discriminant in the square-leading case. -/
theorem quadraticPart :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (a c b : T), a ≠ 0 →
      e (marked K p q d k) = C a * X ^ 2 + C c * X + C b →
      ∀ (f : T) (hf : Prime f),
      letI : (Ideal.span {C f}).IsPrime :=
        (Ideal.span_singleton_prime (prime_C_iff.mpr hf).ne_zero).mpr (prime_C_iff.mpr hf)
      let R := FibreField (C f)
      let x := residue (C f) (e (marked K p q d k))
      let F := K⟮x⟯
      let E := algebraicClosure F R
      (E ≠ ⊥ ↔ ∃ α : K, IsSquare (x - algebraMap K R α)) ∧
      (∀ α : K, IsSquare (x - algebraMap K R α) ↔
        ∃ A D A₀ c₀ : T, a = A^2 ∧ A = D * A₀ ∧ c = D * c₀ ∧ IsRelPrime A₀ c₀ ∧
          Associated f (c₀^2 - 4 * A₀^2 * (b - algebraMap K T α))) ∧
      ∀ (α : K) (z : R), z^2 = x - algebraMap K R α →
        E = F⟮z⟯ ∧ Module.finrank F E = 2 :=
  @KorasRussell.PolynomialCover.Curves.quadratic_part

end KorasRussell.Results
