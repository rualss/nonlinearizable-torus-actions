module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Polynomial base changes of the Koras–Russell equation

The coefficient tower is ordered as `u, (z,t), y`. In particular the last
polynomial is linear in `y`. No multiplicity restriction is placed on `Q`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K : Type*} [CommRing K] (p q d : ℕ) (Q : K[X])

/-- The three independent coordinates `u, z, t`. -/
abbrev Axes (K : Type*) [CommRing K] := MvPolynomial (Fin 2) K[X]

/-- The natural inclusion of the parameter ring. -/
def parameterMap (K : Type*) [CommRing K] : K[X] →+* Axes K :=
  MvPolynomial.C

/-- The defining equation `Q(u)^d y + z^p + t^q + Q(u)`. -/
def equation : Polynomial (Axes K) :=
  C (parameterMap K Q ^ d) * X + C (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ q + parameterMap K Q)

/-- The coordinate ring `K[u,z,t,y]/(Q(u)^d y + z^p + t^q + Q(u))`. -/
abbrev Coordinate := AdjoinRoot (R := Axes K) (equation p q d Q)

/-- The map from `K[u]` to the coordinate ring. -/
def axis : K[X] →+* Coordinate p q d Q :=
  algebraMap K[X] (Coordinate p q d Q)

/-- Polynomial extension by `k` independent variables. -/
abbrev Stabilized (k : ℕ) := MvPolynomial (Fin k) (Coordinate p q d Q)

/-- The marked parameter of the extended ring. -/
def u (k : ℕ) : Stabilized p q d Q k :=
  algebraMap K[X] (Stabilized p q d Q k) X

end KorasRussell.PolynomialCover
