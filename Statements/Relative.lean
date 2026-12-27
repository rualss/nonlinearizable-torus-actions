module

public import KorasRussell.Derivations.Flow
public import KorasRussell.Derivations.LocalSlice
public import KorasRussell.Derivations.Slice

public import Mathlib.RingTheory.Localization.Away.Basic
public import KorasRussell.Derivations.Definitions

@[expose] public section

/-! Independent specifications for results on locally nilpotent derivations. -/
namespace KorasRussell.Results

open LND Polynomial

/-- A slice presents the whole algebra as a polynomial extension of the constants
exactly when the derivation is locally nilpotent. The isomorphism is fixed. -/
theorem slice :
  ∀ {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    (D : Derivation k B B) (s : B), D s = 1 →
    (LocallyNilpotent D ↔ Function.Bijective (aeval (R := ↥(constants D)) s)) :=
  @sliceCriterion

/-- A local slice generates after inverting its invariant derivative.
The equivalence is required to send the indeterminate to the local slice and
to agree with inclusion on every element of the kernel. -/
theorem localSliceEquiv :
  ∀ {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    (D : Derivation k B B) (s : B) (_ : LocallyNilpotent D)
    (_ : IsLeftRegular (D s)) (hc : D (D s) = 0),
    let f : constants D := ⟨D s, hc⟩
    ∃ e : Polynomial (Localization.Away f) ≃ₐ[k] Localization.Away (D s),
      e X = algebraMap B _ s ∧
      ∀ a : constants D, e (C (algebraMap (constants D) (Localization.Away f) a)) =
        algebraMap B _ (a : B) :=
  @localSlice

/-- Factorial closure for nonzero products. -/
theorem closed :
  ∀ {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    (D : Derivation k B B), LocallyNilpotent D → ∀ x y : B, x * y ≠ 0 →
    (x * y ∈ constants D ↔ x ∈ constants D ∧ y ∈ constants D) :=
  @factorialClosure

/-- Locally nilpotent derivations have no nonzero proper logarithmic derivatives. -/
theorem logarithmic :
  ∀ {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    (D : Derivation k B B), LocallyNilpotent D → ∀ x : B, x ∣ D x → D x = 0 :=
  @noLogDerivative

end KorasRussell.Results
