module

public import KorasRussell.CyclicCovers.Splitting.Bound

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Squarefree.Basic

/-! # Components and rank in arbitrary polynomial base changes -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.Results

/-- The upper bound on the number of excess vertical components.
Testing every finite family also rules out infinitely many split primes. -/
theorem splittingBound :
  ∀ {K T ι : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T]
    [Algebra K T] [Fintype ι] (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X]),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < Q.natDegree →
      ∀ f : ι → T, (∀ i, Prime (f i)) → (∀ i j, i ≠ j → ¬Associated (f i) (f j)) →
      (∑ i, (fibreCount Q g (f i) - 1)) <
        branchCount Q g :=
  @KorasRussell.PolynomialCover.Splitting.splitting_bound

/-- Every vertical prime is reduced in the cover. -/
theorem reducedVertical :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X]),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < Q.natDegree →
      ∀ f : T, Prime f → Squarefree (algebraMap T (Pullback Q g) f) ∧ 0 < fibreCount Q g f :=
  @KorasRussell.PolynomialCover.Splitting.reduced_vertical

end KorasRussell.Results
