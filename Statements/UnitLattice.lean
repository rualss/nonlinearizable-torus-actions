module

public import KorasRussell.CyclicCovers.Splitting.UnitLattice

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic

/-! # Exact rank and generation of the generic unit group -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.Results

/-- There is a finite system of representatives for all split divisors. The
generic units are the direct product of the scalar group and a free
abelian group of the exact rank counted by their excess components. -/
theorem unitLattice :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X]),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < Q.natDegree →
      ∃ S : Finset T,
        (∀ f ∈ S, Prime f ∧ 1 < fibreCount Q g f) ∧
        (∀ f ∈ S, ∀ r ∈ S, f ≠ r → ¬Associated f r) ∧
        (∀ f : T, Prime f → 1 < fibreCount Q g f → ∃ r ∈ S, Associated f r) ∧
        let n := ∑ f ∈ S, (fibreCount Q g f - 1)
        n < branchCount Q g ∧
        ∃ φ : ((FractionRing T)ˣ × Multiplicative (Fin n → ℤ)) ≃* (GenericCover Q g)ˣ,
          ∀ c : (FractionRing T)ˣ,
            (φ (c, 1)).val = algebraMap (FractionRing T) (GenericCover Q g) c :=
  @KorasRussell.PolynomialCover.Splitting.unit_lattice

end KorasRussell.Results
