module

public import KorasRussell.CyclicCovers.Splitting.Coprime
public import KorasRussell.CyclicCovers.Splitting.Reduced
public import KorasRussell.CyclicCovers.Splitting.Independent
public import KorasRussell.CyclicCovers.Splitting.UnitRank

/-! # The passage to the generic function field -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

theorem adjoin_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hi : Function.Injective φ) {p : R[X]} {q : S[X]}
    (he : q = p.map φ) (hu : IsUnit p.leadingCoeff) :
    Function.Injective (AdjoinRoot.map φ p q (dvd_of_eq he)) := by
  subst q
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective a
  rw [specialize_mk, AdjoinRoot.mk_eq_zero, dvd_map_unit_leading φ hi hu] at ha
  exact AdjoinRoot.mk_eq_zero.mpr ha

variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] (Q : K[X]) (g : T[X])

theorem generic_relation :
    relation (Q.map (algebraMap K (FractionRing T))) (g.map (algebraMap T (FractionRing T))) =
      (Q.map (algebraMap K T[X]) - C g).map (mapRingHom (algebraMap T (FractionRing T))) := by
  rw [pullback_relation, map_relation, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]

/-- The canonical extension of scalars to the generic curve. -/
def genericMap : Pullback Q g →+* GenericCover Q g :=
  AdjoinRoot.map (mapRingHom (algebraMap T (FractionRing T))) _ _
    (dvd_of_eq (generic_relation Q g))

theorem genericMap_scalar (a : T) :
    genericMap Q g (algebraMap T (Pullback Q g) a) =
      algebraMap (FractionRing T) (GenericCover Q g) (algebraMap T (FractionRing T) a) := by
  change genericMap Q g (AdjoinRoot.of _ (C a)) = AdjoinRoot.of _ (C _)
  rw [genericMap, AdjoinRoot.map_of, coe_mapRingHom, map_C]

variable [IsDomain T]

theorem genericMap_injective (hQ : 0 < Q.natDegree) : Function.Injective (genericMap Q g) :=
  adjoin_map_injective _ (Polynomial.map_injective _ (IsFractionRing.injective _ _))
    (generic_relation Q g) (pullback_leading_unit g Q hQ)

theorem scalarMap_injective (hQ : 0 < Q.natDegree) :
    Function.Injective (algebraMap T (Pullback Q g)) := by
  have hd : 0 < (Q.map (algebraMap K T[X]) - C g).natDegree := by rwa [pullback_degree]
  exact (AdjoinRoot.of.injective_of_degree_ne_zero
    (natDegree_pos_iff_degree_pos.mp hd).ne').comp C_injective

theorem genericMap_unit {a : T} (ha : a ≠ 0) {U : Pullback Q g}
    (hd : U ∣ algebraMap T (Pullback Q g) a) : IsUnit (genericMap Q g U) := by
  have hu : IsUnit (algebraMap T (FractionRing T) a) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr ha)
  apply isUnit_of_dvd_unit (_root_.map_dvd (genericMap Q g) hd)
  rw [genericMap_scalar]
  exact hu.map _

theorem generic_nontrivial (hQ : 0 < Q.natDegree) : Nontrivial (GenericCover Q g) := by
  apply AdjoinRoot.nontrivial
  apply ne_of_gt
  rw [← natDegree_pos_iff_degree_pos, relation_degree, natDegree_map]
  exact hQ

theorem branchCount_eq (hQ : 0 < Q.natDegree) :
    branchCount Q g =
      Nat.card (branches (Q.map (algebraMap K (FractionRing T))) (g.map (algebraMap T _))) := by
  let L := FractionRing T
  have ha := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ)
  have hb : algebraMap K L Q.leadingCoeff ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap K L).injective).mpr ha
  have hu : IsUnit (C (algebraMap K L Q.leadingCoeff)) := (isUnit_iff_ne_zero.mpr hb).map C
  have he (m : ℕ) (a : L) :
      C (algebraMap K L Q.leadingCoeff) * (X ^ m - C (a / algebraMap K L Q.leadingCoeff)) =
        C (algebraMap K L Q.leadingCoeff) * X ^ m - C a := by
    rw [mul_sub, ← _root_.map_mul, mul_div_cancel₀ _ hb]
  unfold branchCount factors branches
  rw [natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    leadingCoeff_map_of_injective (IsFractionRing.injective _ _),
    leadingCoeff_map_of_injective (algebraMap K (FractionRing T)).injective, ← he]
  simp only [hu.dvd_mul_left]
  rfl

end KorasRussell.PolynomialCover.Splitting
