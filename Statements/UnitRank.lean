module

public import KorasRussell.CyclicCovers.Splitting.UnitRank

public import KorasRussell.CyclicCovers.Splitting.UnitDefinitions

/-! # The unit-rank estimate at infinity -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.Results

/-- Every family of units independent modulo scalars has cardinality
at most the number of irreducible factors at infinity minus one. -/
theorem unitRankBound :
  ∀ {L ι : Type*} [Field L] [CharZero L] [Fintype ι] (Q g : L[X]),
    0 < Q.natDegree → 0 < g.natDegree →
    ∀ v : ι → (AdjoinRoot (relation Q g))ˣ,
      (∀ z : ι → ℤ, (∃ a : L, ↑(∏ i, v i ^ z i) = algebraMap L (AdjoinRoot (relation Q g)) a) → z = 0) →
      Fintype.card ι < Nat.card (branches Q g) :=
  @KorasRussell.PolynomialCover.Splitting.unit_rank_bound

end KorasRussell.Results
