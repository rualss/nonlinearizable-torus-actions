module

public import KorasRussell.CyclicCovers.Splitting.UnitDefinitions

/-! # Vertical factors and the generic coefficient field -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {R : Type*} [CommRing R]

/-- Monic irreducible divisors of a univariate polynomial. -/
def factors (P : R[X]) : Set R[X] :=
  {h | h.Monic ∧ Irreducible h ∧ h ∣ P}

/-- The field of rational functions on a prime divisor of the base. -/
abbrev FibreField (a : R) := FractionRing (R ⧸ Ideal.span {a})

/-- The irreducible factors on the generic fibre above `a`. -/
abbrev components (P : R[X]) (a : R) :=
  factors (P.map (Discriminant.residue a))

variable {K T : Type*} [CommRing K] [CommRing T] [Algebra K T]

/-- The number of irreducible factors over `Frac(T[w]/(f))`.
Here the polynomial variable of the principal quotient is `u`. -/
def fibreCount (Q : K[X]) (g : T[X]) (f : T) : ℕ :=
  Nat.card (components (Q.map (algebraMap K T[X]) - C g) (C f))

/-- The relation after extension to the function field of `T`. -/
abbrev GenericCover (Q : K[X]) (g : T[X]) :=
  AdjoinRoot (relation (Q.map (algebraMap K (FractionRing T)))
    (g.map (algebraMap T (FractionRing T))))

/-- Count the irreducible factors of the unnormalized binomial at infinity
over the fraction ring, which is a field in a polynomial decomposition. -/
def branchCount (Q : K[X]) (g : T[X]) : ℕ :=
  Nat.card (factors (C (algebraMap K (FractionRing T) Q.leadingCoeff) *
    X ^ Nat.gcd Q.natDegree g.natDegree - C (algebraMap T (FractionRing T) g.leadingCoeff)))

end KorasRussell.PolynomialCover.Splitting
