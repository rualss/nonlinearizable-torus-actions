module

public import KorasRussell.Derivations.Generators

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import KorasRussell.Derivations.BracketDefinitions

/-! Generator-level specifications. The signs in the minors use the ordered rows
D, E and the commutator [D,E]. -/

@[expose] public section
namespace KorasRussell.Results

open LND

universe u
variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Algebra k B]

theorem matrixRank :
  ∀ (D E : Derivation k B B), LocallyNilpotent D → LocallyNilpotent E →
    D ≠ 0 → E ≠ 0 → constants D ≠ constants E → Algebra.trdeg k B = 4 →
    ∀ {ι : Type u} [Finite ι] (g : ι → B), Algebra.adjoin k (Set.range g) = ⊤ →
    Algebra.trdeg k (common D E) +
      (Matrix.of fun (i : Fin 5) (j : ι) => algebraMap B (FractionRing B)
        (![D,E,⁅D,E⁆,⁅D,⁅D,E⁆⁆,⁅E,⁅D,E⁆⁆] i (g j))).rank = 4 :=
  (@KorasRussell.LND.matrixRank k B _ _ _ _ _ _)

theorem commonPairMinors :
  ∀ (D E : Derivation k B B), LocallyNilpotent D → LocallyNilpotent E →
    D ≠ 0 → E ≠ 0 → constants D ≠ constants E → Algebra.trdeg k B = 4 →
    ∀ {ι : Type u} (g : ι → B), Algebra.adjoin k (Set.range g) = ⊤ →
    ((∀ i j l, Matrix.det
      !![D (g i), D (g j), D (g l); E (g i), E (g j), E (g l);
         ⁅D,E⁆ (g i), ⁅D,E⁆ (g j), ⁅D,E⁆ (g l)] = 0) ↔
      ∃ x : Fin 2 → common D E, AlgebraicIndependent k x) :=
  (@KorasRussell.LND.commonPairMinors k B _ _ _ _ _ _)

end KorasRussell.Results
