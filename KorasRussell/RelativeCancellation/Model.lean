module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The polynomial pair over the marked plane

Use the coefficient polynomial G in P(x,u) = x G(x,u). The second invariant
is defined without division. The exponent m is a natural number throughout.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Model

abbrev Plane (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k
abbrev Three (k : Type*) [CommRing k] := MvPolynomial (Fin 3) k

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- First function on the ambient triple. -/
def first (m : ℕ) (x y z : R) := x * z - y^m

/-- S = x G(x,u) + F(u) y, written using the first function u. -/
def middle (F : Polynomial k) (G : Plane k) (x y u : R) :=
  x * aeval ![x,u] G + Polynomial.aeval u F * y

/-- The divided difference of a pure power, including the diagonal. -/
def difference (m : ℕ) (s t : R) : R :=
  ∑ i ∈ Finset.range m, s^i * t^(m - 1 - i)

/-- The polynomial representing v for the specified input value of u. -/
def secondAt (m : ℕ) (F : Polynomial k) (G : Plane k) (x y z u : R) :=
  let f := Polynomial.aeval u F
  f^m * z + aeval ![x,u] G * difference m (middle F G x y u) (f*y)

/-- The actual second function on the ambient triple. -/
def second (m : ℕ) (F : Polynomial k) (G : Plane k) (x y z : R) :=
  secondAt m F G x y z (first m x y z)

variable (m : ℕ) (F : Polynomial k) (G : Plane k)

def u (k : Type*) [CommRing k] (m : ℕ) : Three k := first m (X 0) (X 1) (X 2)

def s : Three k := middle F G (X 0) (X 1) (u k m)

def v : Three k := second m F G (X 0) (X 1) (X 2)

/-- The parameter inverted on the marked plane. -/
def denominator : Plane k := Polynomial.aeval (X 0) F * X 1

/-- The same parameter pulled back to the triple. -/
def speed : Three k := Polynomial.aeval (u k m) F * v m F G

abbrev OpenBase := Localization.Away (denominator F)
abbrev OpenThree := Localization.Away (speed m F G)

end KorasRussell.Relative.Model
