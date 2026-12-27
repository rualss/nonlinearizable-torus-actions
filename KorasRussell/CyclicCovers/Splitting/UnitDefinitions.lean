module

public import KorasRussell.CyclicCovers.Splitting.Definitions
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Units modulo scalars and the binomial at infinity -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {L : Type*} [Field L]

/-- The irreducible monic divisors of the binomial at infinity. -/
def branches (Q g : L[X]) : Set L[X] :=
  {h | h.Monic ∧ Irreducible h ∧
    h ∣ X ^ Nat.gcd Q.natDegree g.natDegree - C (g.leadingCoeff / Q.leadingCoeff)}

/-- Multiplicative independence modulo the diagonal group of scalars. -/
def IndependentUnits {L A ι : Type*} [CommRing L] [CommRing A] [Algebra L A] [Fintype ι] (v : ι → Aˣ) : Prop :=
  ∀ z : ι → ℤ, (∃ a : L, ↑(∏ i, v i ^ z i) = algebraMap L A a) → z = 0

end KorasRussell.PolynomialCover.Splitting
