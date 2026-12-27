module

public import KorasRussell.Discriminant.Definitions
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! # The generic quadratic algebra and its scalar units -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] (P : T[X])

/-- The generic double cover with coefficient field `Frac(T)`. -/
abbrev GenericDouble :=
  QuadraticAlgebra (FractionRing T)[X] (P.map (algebraMap T (FractionRing T))) 0

/-- Embed the scalar unit group into the generic double cover. -/
def scalarUnit : (FractionRing T)ˣ →* (GenericDouble P)ˣ :=
  Units.map (algebraMap (FractionRing T) (GenericDouble P)).toMonoidHom

end KorasRussell.Discriminant
