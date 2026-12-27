module

public import KorasRussell.Derivations.CommonKernel

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import KorasRussell.Derivations.BracketDefinitions

/-!
The common-kernel part of the finite bracket criterion has a stronger
form without the dimension and slice assumptions.
-/

@[expose] public section
namespace KorasRussell.Results

open LND

universe u
variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Algebra k B]

/-- On each kernel the other derivation is a regular multiple of a locally
nilpotent derivation whose kernel is exactly the common subalgebra. -/
theorem commonKernels :
  ∀ (D E : Derivation k B B), LocallyNilpotent D → LocallyNilpotent E →
    D ≠ 0 → E ≠ 0 → constants D ≠ constants E → dependentBracket D E →
    (∃ (δ : Derivation k (constants D) (constants D)) (g : B), g ≠ 0 ∧
      LocallyNilpotent δ ∧ δ ≠ 0 ∧ (∀ a : constants D, E a = g * δ a) ∧
      (∀ a : constants D, δ a = 0 ↔ (a : B) ∈ common D E)) ∧
    (∃ (δ : Derivation k (constants E) (constants E)) (g : B), g ≠ 0 ∧
      LocallyNilpotent δ ∧ δ ≠ 0 ∧ (∀ a : constants E, D a = g * δ a) ∧
      (∀ a : constants E, δ a = 0 ↔ (a : B) ∈ common D E)) :=
  (@KorasRussell.LND.commonKernels k B _ _ _ _ _ _)

end KorasRussell.Results
