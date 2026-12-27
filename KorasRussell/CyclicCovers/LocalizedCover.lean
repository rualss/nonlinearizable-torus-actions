module

public import KorasRussell.CyclicCovers.Intrinsic
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Localizing a polynomial cover on the base -/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

section Adjoin

variable {R : Type*} [CommRing R] (M : Submonoid R)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization M S]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

include M

/-- Adjoining a root commutes with localization, and hence unique
factorization descends from the original monogenic algebra to the one
over the localization. -/
theorem localized_adjoinRoot_factorial (p : R[X]) [UniqueFactorizationMonoid (AdjoinRoot p)] :
    UniqueFactorizationMonoid (AdjoinRoot (p.map (algebraMap R S))) := by
  let f := algebraMap R S
  let e := AdjoinRoot.map f p (p.map f) dvd_rfl
  let : Algebra (AdjoinRoot p) (AdjoinRoot (p.map f)) := e.toAlgebra
  have he : (AdjoinRoot.mk (p.map f)).comp (algebraMap R[X] S[X]) =
      (algebraMap (AdjoinRoot p) (AdjoinRoot (p.map f))).comp (AdjoinRoot.mk p) :=
    RingHom.ext fun g ↦ (specialize_mk f p g).symm
  have hk : RingHom.ker (AdjoinRoot.mk (p.map f)) ≤
      (RingHom.ker (AdjoinRoot.mk p)).map (algebraMap R[X] S[X]) := by
    intro g hg
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_eq_zero.mp (RingHom.mem_ker.mp hg)
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap R[X] S[X])
      (show p ∈ RingHom.ker (AdjoinRoot.mk p) from AdjoinRoot.mk_self))
  have := IsLocalization.of_surjective (M.map C) S[X] (AdjoinRoot.mk p)
    AdjoinRoot.mk_surjective (AdjoinRoot.mk (p.map f)) AdjoinRoot.mk_surjective he hk
  exact UniqueFactorizationMonoid.of_isLocalization ((M.map C).map (AdjoinRoot.mk p))
    (AdjoinRoot (p.map f))

end Adjoin

/-- Factoriality of the pullback along a marked function persists after
localization on the base. -/
theorem localized_pullback_factorial {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
    (M : Submonoid R) (S : Type*) [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower K R S] [IsLocalization M S]
    (Q : K[X]) (x : R) [UniqueFactorizationMonoid (Pullback Q x)] :
    UniqueFactorizationMonoid (Pullback Q (algebraMap R S x)) := by
  have H := localized_adjoinRoot_factorial M S (Q.map (algebraMap K R) - C x)
  rw [Polynomial.map_sub, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, map_C] at H
  exact H

end KorasRussell.PolynomialCover
