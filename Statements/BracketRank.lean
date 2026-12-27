module

public import KorasRussell.Derivations.Rank

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import KorasRussell.Derivations.BracketDefinitions

/-! Common invariants of two additive actions on a four-dimensional domain. -/

@[expose] public section
namespace KorasRussell.Results

open LND

universe u
variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Algebra k B]

/-- Module rank plus transcendence degree of the simultaneous kernel. -/
theorem commonRank :
  ∀ (D E : Derivation k B B), LocallyNilpotent D → LocallyNilpotent E →
    D ≠ 0 → E ≠ 0 → constants D ≠ constants E → Algebra.trdeg k B = 4 →
    Algebra.trdeg k (common D E) + bracketRank D E = 4 :=
  (@KorasRussell.LND.commonRank k B _ _ _ _ _ _)

/-- The three initial fields are dependent exactly when a common pair exists. -/
theorem commonPair :
  ∀ (D E : Derivation k B B), LocallyNilpotent D → LocallyNilpotent E →
    D ≠ 0 → E ≠ 0 → constants D ≠ constants E → Algebra.trdeg k B = 4 →
    (dependentBracket D E ↔ ∃ x : Fin 2 → common D E, AlgebraicIndependent k x) :=
  (@KorasRussell.LND.commonPair k B _ _ _ _ _ _)

end KorasRussell.Results
