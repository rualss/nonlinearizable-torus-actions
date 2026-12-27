module

public import KorasRussell.Derivations.Directions.Quadrics

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import KorasRussell.Derivations.Directions.Definitions

/-! Quadratic equations and evaluation over arbitrary rings. -/

@[expose] public section
namespace KorasRussell.Results

open LND.Directions MvPolynomial

theorem directionQuadrics :
  ∀ {R : Type*} [CommRing R] (D : VectorField R) (i j l : Fin 4) (m : Fin 4 →₀ ℕ),
    IsHomogeneous ((minor (change (C : R →+* Space R) D) (direction X) i j l).coeff m) 2 :=
  @KorasRussell.LND.Directions.directionQuadrics

theorem directionTest :
  ∀ {R S : Type*} [CommRing R] [CommRing S] (D : VectorField R)
    (f : R →+* S) (v : Fin 4 → S),
    equations D ≤ RingHom.ker (eval₂Hom f v) ↔
      ∀ i j l, minor (change f D) (direction v) i j l = 0 :=
  @KorasRussell.LND.Directions.directionTest

end KorasRussell.Results
