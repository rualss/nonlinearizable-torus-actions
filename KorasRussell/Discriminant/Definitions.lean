module

public import KorasRussell.CyclicCovers.Pullback
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Group.Even

/-! # The square test over a vertical divisor and the Pell equation -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T]

/-- The coefficient map to the fraction ring of a height-one fibre. -/
def residue (f : T) : T →+* FractionRing (T ⧸ Ideal.span {f}) :=
  (algebraMap (T ⧸ Ideal.span {f}) _).comp (Ideal.Quotient.mk _)

/-- The reduced polynomial is a square over the function field of `f=0`. -/
def SquareMod (P : T[X]) (f : T) : Prop :=
  IsSquare (P.map (residue f))

/-- A nontrivial solution of the polynomial Pell equation over the fraction ring. -/
def Pell (P : T[X]) : Prop :=
  ∃ M N : (FractionRing T)[X], N ≠ 0 ∧ M ^ 2 - P.map (algebraMap T _) * N ^ 2 = 1

/-- An integral solution of the norm equation for a principal divisor. -/
def NormSolution (K : Type*) [CommRing K] [Algebra K T] (P : T[X]) (f : T) : Prop :=
  ∃ (M N : T[X]) (c : K), N ≠ 0 ∧ c ≠ 0 ∧
    M ^ 2 - P * N ^ 2 = C (algebraMap K T c * f)

end KorasRussell.Discriminant
