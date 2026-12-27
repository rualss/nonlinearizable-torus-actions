module

public import KorasRussell.CyclicCovers.Splitting.Coprime

public import KorasRussell.CyclicCovers.Splitting.Definitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Non-splitting for coprime degrees -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.Results

/-- Splitting, §1, Theorem 1, the coprime-degree case. The map on
coefficients sends each prime to a prime in the polynomial cover. The
corresponding polynomial over the function field of the divisor is
irreducible. -/
theorem coprimeNonsplitting :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X]),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < Q.natDegree →
      Nat.Coprime g.natDegree Q.natDegree →
      ∀ f : T, Prime f → Prime (algebraMap T (Pullback Q g) f) ∧
        Irreducible (fibreEquation Q g f) :=
  @KorasRussell.PolynomialCover.Splitting.coprime_nonsplitting

end KorasRussell.Results
