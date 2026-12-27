module

public import KorasRussell.CyclicCovers.Splitting.Cyclic

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Splitting in cyclic covers -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting
open KorasRussell.Discriminant (residue)

namespace KorasRussell.Results

/-- The factor count at infinity is the greatest common divisor of the
two degrees for which the leading coefficient is a corresponding power. -/
theorem branchesAtInfinity :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X]),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < Q.natDegree →
      let s := branchCount Q g
      s ∣ Nat.gcd Q.natDegree g.natDegree ∧
        (∃ c : T, c ^ s = g.leadingCoeff) ∧
        ∀ j : ℕ, j ∣ Nat.gcd Q.natDegree g.natDegree →
          (∃ c : T, c ^ j = g.leadingCoeff) → j ∣ s :=
  @KorasRussell.PolynomialCover.Splitting.branches_at_infinity

/-- All cyclic exponents, including composite exponents. -/
theorem cyclicSplitting :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 0 < p → Nat.Coprime p q → 0 < d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (m : ℕ) (α : K),
      e (marked K p q d k) = g → 0 < g.natDegree → 0 < m →
      let Q := X ^ m + C α
      let r : T → ℕ := fibreCount Q g
      (∀ f : T, Prime f →
        r f ∣ branchCount Q g ∧ r f ∣ m ∧
        (∃ c : (FibreField f)[X], c ^ r f =
          (g - algebraMap K T[X] α).map (residue f)) ∧
        ∀ j : ℕ, j ∣ m →
          (∃ c : (FibreField f)[X], c ^ j =
            (g - algebraMap K T[X] α).map (residue f)) → j ∣ r f) ∧
      ∀ f h : T, Prime f → Prime h → ¬Associated f h → Nat.Coprime (r f) (r h) :=
  @KorasRussell.PolynomialCover.Splitting.cyclic_splitting

end KorasRussell.Results
