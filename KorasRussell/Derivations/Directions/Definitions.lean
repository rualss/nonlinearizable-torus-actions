module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Ideal.Span
public import KorasRussell.Derivations.BracketDefinitions

/-!
# Direction equations

The coordinate order is x, y, z, w. In a nested polynomial ring the
coefficient variables a, b, c, d are the four entries of a direction.
The coefficients of every three-column determinant are taken before
projectivization or reduction.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

abbrev Space (R : Type*) [CommRing R] := MvPolynomial (Fin 4) R
abbrev VectorField (R : Type*) [CommRing R] := Derivation R (Space R) (Space R)

variable {R S : Type*} [CommRing R] [CommRing S]

/-- A constant vector field in the four fixed coordinates. -/
def direction (a : Fin 4 → R) : VectorField R :=
  mkDerivation R (fun i => C (a i))

/-- The order-three minor with rows D, E, [D,E] and columns i,j,l. -/
def minor (D E : VectorField R) (i j l : Fin 4) : Space R :=
  Matrix.det !![D (X i), D (X j), D (X l);
    E (X i), E (X j), E (X l);
    ⁅D,E⁆ (X i), ⁅D,E⁆ (X j), ⁅D,E⁆ (X l)]

/-- Base change on the coefficients of a polynomial vector field. -/
def change (f : R →+* S) (D : VectorField R) : VectorField S :=
  mkDerivation S (fun i => MvPolynomial.map f (D (X i)))

/-- The homogeneous ideal cut out by all coefficients of the generic minors. -/
def equations (D : VectorField R) : Ideal (Space R) :=
  Ideal.span {p | ∃ (i j l : Fin 4) (m : Fin 4 →₀ ℕ),
    p = (minor (change (C : R →+* Space R) D) (direction X) i j l).coeff m}

/-- The first example, with a deformation parameter. -/
def family (τ : R) : VectorField R :=
  let x : Space R := X 0
  let y : Space R := X 1
  let w₀ := X 3 - C τ * x^2 * y^2
  let z₀ := X 2 - x^2 * w₀^2
  mkDerivation R ![1, 2*x*z₀^2, 2*x*w₀^2, 2*C τ*x*y^2 + 4*C τ*x^3*y*z₀^2]

/-- The second example, which fixes w. -/
def fixedFourth (R : Type*) [CommRing R] : VectorField R :=
  let x : Space R := X 0
  let y : Space R := X 1
  let z₀ := X 2 - x^2 * y^2
  mkDerivation R ![1, 2*x*z₀^2, 2*x*y^2 + 4*x^3*y*z₀^2, 0]

end KorasRussell.LND.Directions
