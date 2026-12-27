module

public import KorasRussell.CyclicCovers.Curves.AlgebraicDegree

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.Algebra

/-! # The algebraic part of the function field of any vertical divisor -/

public section

open Polynomial IntermediateField
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting
open KorasRussell.Discriminant (residue)

namespace KorasRussell.Results

/-- The extension is finite and its degree divides the original degree
in the free variable. This includes the case where the polynomial
reduces to a coefficient on the divisor. -/
theorem algebraicDegree :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]),
      e (marked K p q d k) = g → 0 < g.natDegree →
      ∀ (f : T) (hf : Prime f),
      letI : (Ideal.span {C f}).IsPrime :=
        (Ideal.span_singleton_prime (prime_C_iff.mpr hf).ne_zero).mpr (prime_C_iff.mpr hf)
      let R := FibreField (C f)
      let x := residue (C f) g
      let F := K⟮x⟯
      Transcendental K x ∧ FiniteDimensional F (algebraicClosure F R) ∧
        Module.finrank F (algebraicClosure F R) ∣ g.natDegree :=
  @KorasRussell.PolynomialCover.Curves.algebraic_degree

end KorasRussell.Results
