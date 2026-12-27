module

public import KorasRussell.CyclicCovers.Splitting.CoprimeDegree
public import KorasRussell.CyclicCovers.Specialization
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization

/-! # Primality before and after extension to the function field of a divisor -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

section Principal

variable {R S : Type*} [CommRing R] [CommRing S]

theorem specialized_domain (φ : R →+* S) (hφ : Function.Surjective φ)
    (a : R) (ha : ∀ b, φ b = 0 ↔ a ∣ b) (p : R[X])
    (hp : Prime (AdjoinRoot.of p a)) :
    IsDomain (AdjoinRoot (p.map φ)) := by
  let ψ := AdjoinRoot.map φ p (p.map φ) dvd_rfl
  have hs : Function.Surjective ψ := by
    intro x
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨g, rfl⟩ := Polynomial.map_surjective φ hφ b
    exact ⟨AdjoinRoot.mk p g, specialize_mk φ p g⟩
  have hk : ∀ b, ψ b = 0 ↔ AdjoinRoot.of p a ∣ b :=
    specialize_eq_zero_iff φ hφ a ha p
  have : Nontrivial (AdjoinRoot (p.map φ)) := by
    apply nontrivial_of_ne 1 0
    intro h
    exact hp.not_isUnit (isUnit_of_dvd_one ((hk _).mp ((map_one ψ).trans h)))
  have : NoZeroDivisors (AdjoinRoot (p.map φ)) := by
    constructor
    intro x y he
    obtain ⟨r, rfl⟩ := hs x
    obtain ⟨s, rfl⟩ := hs y
    rw [← _root_.map_mul, hk] at he
    rw [hk, hk]
    exact hp.dvd_or_dvd he
  exact NoZeroDivisors.to_isDomain _

/-- A unit-leading polynomial reflects divisibility along an injective
coefficient homomorphism, by monic division. -/
theorem dvd_map_unit_leading (φ : R →+* S) (hi : Function.Injective φ)
    {p q : R[X]} (hu : IsUnit p.leadingCoeff) :
    p.map φ ∣ q.map φ ↔ p ∣ q := by
  let a := (↑hu.unit⁻¹ : R)
  have ha : IsUnit (C a) := (hu.unit⁻¹).isUnit.map C
  have hm : (C a * p).Monic := by
    rw [Monic, leadingCoeff_C_mul_of_isUnit (hu.unit⁻¹).isUnit]
    exact hu.val_inv_mul
  have h := Polynomial.map_dvd_map φ hi (y := q) hm
  have hb : IsUnit ((C a).map φ) := ha.map (mapRingHom φ)
  rw [Polynomial.map_mul, hb.mul_left_dvd, ha.mul_left_dvd] at h
  exact h

theorem prime_of_prime_map [IsDomain R] (φ : R →+* S) (hi : Function.Injective φ)
    {p : R[X]} (hu : IsUnit p.leadingCoeff) (hp : Prime (p.map φ)) : Prime p := by
  refine ⟨leadingCoeff_ne_zero.mp hu.ne_zero, fun h ↦ hp.not_isUnit (h.map (mapRingHom φ)),
    fun x y h ↦ ?_⟩
  have hd := Polynomial.map_dvd φ h
  rw [Polynomial.map_mul] at hd
  rw [← dvd_map_unit_leading φ hi hu, ← dvd_map_unit_leading φ hi hu]
  exact hp.dvd_or_dvd hd

theorem map_prime_localization (M : Submonoid R) [Algebra R S] [IsLocalization M S]
    {p : R} (hp : Prime p) (hn : algebraMap R S p ≠ 0) (hu : ¬IsUnit (algebraMap R S p)) :
    Prime (algebraMap R S p) :=
  (IsLocalization.toLocalizationMap M S).map_prime hp hn hu

theorem prime_of_domain_adjoinRoot {F : R[X]} (hd : 0 < F.natDegree)
    (hdom : IsDomain (AdjoinRoot F)) : Prime F :=
  (Ideal.span_singleton_prime (ne_zero_of_natDegree_gt hd)).mp
    ((Ideal.Quotient.isDomain_iff_prime (Ideal.span {F})).mp hdom)

end Principal

variable {T : Type*} [CommRing T] [IsDomain T]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem prime_to_fraction (p : T[X][X]) (hp : Prime p) (hd : 0 < p.natDegree) :
    Prime (p.map (mapRingHom (algebraMap T (FractionRing T)))) := by
  let ρ := mapRingHom (algebraMap T (FractionRing T))
  have hi : Function.Injective ρ :=
    Polynomial.map_injective _ (IsFractionRing.injective _ _)
  have hn := (Polynomial.map_eq_zero_iff hi).not.mpr hp.ne_zero
  have hu : ¬IsUnit (p.map ρ) := by
    intro h
    have := natDegree_eq_zero_of_isUnit h
    rw [natDegree_map_eq_of_injective hi] at this
    exact hd.ne' this
  let M := ((nonZeroDivisors T).map (C : T →+* T[X])).map (C : T[X] →+* T[X][X])
  have hρ : algebraMap T[X][X] (FractionRing T)[X][X] p = p.map ρ := by
    rw [Polynomial.algebraMap_def, coe_mapRingHom, Polynomial.algebraMap_def]
  rw [← hρ] at hn hu ⊢
  exact map_prime_localization (R := T[X][X]) (S := (FractionRing T)[X][X]) M hp hn hu

theorem map_relation {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (Q g : R[X]) :
    (relation Q g).map (mapRingHom φ) = relation (Q.map φ) (g.map φ) := by
  rw [relation, Polynomial.map_sub, Polynomial.map_map, map_C, relation, Polynomial.map_map]
  have h : (mapRingHom φ).comp C = C.comp φ := RingHom.ext fun x ↦ map_C φ
  rw [h]
  rfl

theorem scalar_prime_iff_generic (Q g : T[X]) (hQ : 0 < Q.natDegree)
    (hu : IsUnit Q.leadingCoeff) {f : T} (hf : Prime f) :
    Prime (algebraMap T (AdjoinRoot (relation Q g)) f) ↔
      Prime (relation (Q.map (Discriminant.residue f)) (g.map (Discriminant.residue f))) := by
  let I := Ideal.span {f}
  have : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let π := Ideal.Quotient.mk I
  let ρ := algebraMap (T ⧸ I) (FractionRing (T ⧸ I))
  let E := (relation Q g).map (mapRingHom π)
  have he : relation (Q.map (Discriminant.residue f)) (g.map (Discriminant.residue f)) =
      E.map (mapRingHom ρ) := by
    unfold E
    rw [map_relation, map_relation, Polynomial.map_map, Polynomial.map_map]
    rfl
  have hφ : Function.Surjective (mapRingHom π) :=
    Polynomial.map_surjective π Ideal.Quotient.mk_surjective
  have hk : ∀ a, mapRingHom π a = 0 ↔ C f ∣ a :=
    map_eq_zero_iff_C_dvd π f (fun a ↦ Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
  have hlead : IsUnit (relation Q g).leadingCoeff := by
    rw [relation_leading Q g hQ]
    exact hu.map C
  have hdeg : 0 < E.natDegree := by
    unfold E
    rw [natDegree_map_of_leadingCoeff_ne_zero _ (hlead.map _).ne_zero, relation_degree]
    exact hQ
  rw [he]
  constructor
  · intro h
    have hdom := specialized_domain (mapRingHom π) hφ (C f) hk (relation Q g) h
    have hprime : Prime E := prime_of_domain_adjoinRoot hdeg hdom
    exact prime_to_fraction E hprime hdeg
  · intro h
    have hE : IsUnit E.leadingCoeff := by
      unfold E
      rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (hlead.map _).ne_zero]
      exact hlead.map _
    have hi : Function.Injective (mapRingHom ρ) :=
      Polynomial.map_injective ρ (IsFractionRing.injective _ _)
    have hpr := prime_of_prime_map _ hi hE h
    have hn := (map_ne_zero_iff _ (coefficient_injective g hQ)).mpr hf.ne_zero
    exact prime_of_specialization _ hφ _ hk _ hn hpr

end KorasRussell.PolynomialCover.Splitting
