module

public import KorasRussell.CyclicCovers.Splitting.Geometry

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Smooth.Basic

/-! # Smoothness and geometric integrality of the generic curve -/

@[expose] public section

open scoped TensorProduct
open Polynomial
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.Results

/-- Smoothness is Mathlib algebraic smoothness. Geometric integrality
requires the coordinate ring to stay a domain over every field extension. -/
theorem genericCurve :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X]),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < Q.natDegree →
      Algebra.Smooth (FractionRing T) (GenericCover Q g) ∧
        ∀ (E : Type*) [Field E] [Algebra (FractionRing T) E],
          IsDomain (E ⊗[FractionRing T] GenericCover Q g) :=
  @KorasRussell.PolynomialCover.Splitting.generic_curve

end KorasRussell.Results
