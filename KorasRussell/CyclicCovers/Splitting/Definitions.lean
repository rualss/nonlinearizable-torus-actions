module

public import KorasRussell.CyclicCovers.Pullback
public import KorasRussell.Discriminant.Definitions

/-! # The vertical fibres of a polynomial cover -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {K T : Type*} [CommRing K] [CommRing T] [Algebra K T]

/-- The two-variable relation `Q(u)-g(w)`, with coefficients in `T`. -/
def relation (Q g : T[X]) : Polynomial T[X] := Q.map C - C g

/-- The polynomial defining the generic fibre over a prime divisor
of the coefficient ring. The first indeterminate is `w`, the second `u`. -/
def fibreEquation (Q : K[X]) (g : T[X]) (f : T) :
    Polynomial (Polynomial (FractionRing (T ⧸ Ideal.span {f}))) :=
  relation (Q.map ((Discriminant.residue f).comp (algebraMap K T)))
    (g.map (Discriminant.residue f))

end KorasRussell.PolynomialCover.Splitting
