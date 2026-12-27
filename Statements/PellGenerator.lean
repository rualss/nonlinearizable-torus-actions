module

public import KorasRussell.Discriminant.PellGenerator

public import KorasRussell.Discriminant.GenericDefinitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Generators of the generic quadratic units and the norm-one group -/

public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.Discriminant

namespace KorasRussell.Results

/-- A split vertical divisor gives an integral unit generator modulo the
generic scalars. Its normalized square generates the norm-one solutions
up to sign. -/
theorem pellGenerator :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]),
      e (marked K p q d k) = g → 0 < g.natDegree →
      ∀ (α : K) (f : T), Prime f →
      let P := g - algebraMap K T[X] α
      SquareMod P f →
      ∃ (M N : T[X]) (c : K) (V : (GenericDouble P)ˣ) (δ : (FractionRing T)ˣ),
        N ≠ 0 ∧ c ≠ 0 ∧ M ^ 2 - P * N ^ 2 = C (algebraMap K T c * f) ∧
        V.val = ⟨M.map (algebraMap T _), N.map (algebraMap T _)⟩ ∧
        δ.val = algebraMap T _ (algebraMap K T c * f) ∧
        (∀ W : (GenericDouble P)ˣ, ∃ (b : (FractionRing T)ˣ) (n : ℤ),
          W = scalarUnit P b * V ^ n) ∧
        ∀ W : (GenericDouble P)ˣ, W.val.norm = 1 ↔
          ∃ n : ℤ, W = (V ^ 2 / scalarUnit P δ) ^ n ∨ W = -(V ^ 2 / scalarUnit P δ) ^ n :=
  @KorasRussell.Discriminant.pell_generator

end KorasRussell.Results
