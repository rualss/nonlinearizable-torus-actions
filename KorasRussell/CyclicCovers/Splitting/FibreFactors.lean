module

public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import KorasRussell.CyclicCovers.Splitting.Fibre
public import KorasRussell.CyclicCovers.Splitting.Branches
public import KorasRussell.Discriminant.Residue

/-! # The factors of a generic vertical fibre -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel clear_residue_polynomial)

namespace KorasRussell.PolynomialCover.Splitting

section FactorSet

variable {L : Type*} [Field L] {B : L[X]}

theorem factors_finite (h : B ≠ 0) : Finite (factors B) := by
  let := fintypeSubtypeMonicDvd B h
  exact Finite.of_injective
    (fun p : factors B ↦ (⟨p.val,p.property.1,p.property.2.2⟩ : {p : L[X] // p.Monic ∧ p ∣ B}))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {p : L[X] // p.Monic ∧ p ∣ B} ↦ z.val) h))

theorem factors_nonempty (h : 0 < B.natDegree) : Nonempty (factors B) := by
  classical
  obtain ⟨p, hp, hd⟩ := exists_irreducible_of_natDegree_pos h
  have hn := normalize_associated p
  exact ⟨⟨normalize p, monic_normalize hp.ne_zero, hn.symm.irreducible hp, hn.dvd.trans hd⟩⟩

theorem factors_dvd_iff (hs : Squarefree B) {a : L[X]} :
    B ∣ a ↔ ∀ f : factors B, f.val ∣ a := by
  refine ⟨fun h f ↦ f.property.2.2.trans h, fun h ↦ ?_⟩
  have hh := expand_dvd_of_all 1 B a hs
    (fun p hm hi hd ↦ by rw [expand_one]; exact h ⟨p, hm, hi, hd⟩)
  rwa [expand_one] at hh

end FactorSet

variable {R : Type*} [CommRing R] {a : R} {P : R[X]}

/-- The map to the component represented by an irreducible factor. -/
def componentMap (h : components P a) : AdjoinRoot P →+* AdjoinRoot h.val :=
  AdjoinRoot.map (residue a) P h.val h.property.2.2

theorem componentMap_mk (h : components P a) (b : R[X]) :
    componentMap h (AdjoinRoot.mk P b) = AdjoinRoot.mk h.val (b.map (residue a)) := by
  rw [componentMap, AdjoinRoot.map, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.algebraMap_eq,
    ← aeval_def, AdjoinRoot.aeval_eq]

theorem componentMap_scalar (ha : Prime a) (h : components P a) (b : R) :
    componentMap h (AdjoinRoot.of P b) = 0 ↔ a ∣ b := by
  have := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have hi := AdjoinRoot.of.injective_of_degree_ne_zero (degree_pos_of_irreducible h.property.2.1).ne'
  rw [componentMap, AdjoinRoot.map_of, map_eq_zero_iff _ hi, residue_kernel ha]

theorem scalar_dvd_mk_iff (ha : Prime a) (hu : IsUnit P.leadingCoeff) (b : R[X]) :
    AdjoinRoot.of P a ∣ AdjoinRoot.mk P b ↔
      P.map (residue a) ∣ b.map (residue a) := by
  let I := Ideal.span {a}
  have : I.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  let π := Ideal.Quotient.mk I
  have hk : ∀ b, π b = 0 ↔ a ∣ b :=
    fun b ↦ Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have hv : IsUnit (P.map π).leadingCoeff := by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero _ (hu.map _).ne_zero]
    exact hu.map _
  rw [← specialize_eq_zero_iff π Ideal.Quotient.mk_surjective a hk P,
    specialize_mk, AdjoinRoot.mk_eq_zero,
    ← dvd_map_unit_leading (algebraMap (R ⧸ I) (FractionRing (R ⧸ I)))
      (IsFractionRing.injective _ _) hv, Polynomial.map_map, Polynomial.map_map]
  rfl

theorem scalar_dvd_iff_components (ha : Prime a) (hu : IsUnit P.leadingCoeff)
    (hs : Squarefree (P.map (residue a))) (x : AdjoinRoot P) :
    AdjoinRoot.of P a ∣ x ↔ ∀ h : components P a, componentMap h x = 0 := by
  have := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [scalar_dvd_mk_iff ha hu, factors_dvd_iff hs]
  apply forall_congr'
  intro h
  rw [componentMap_mk, AdjoinRoot.mk_eq_zero]

theorem squarefree_vertical_scalar [IsDomain R] [IsDomain (AdjoinRoot P)] (ha : Prime a)
    (hd : 0 < P.natDegree) (hu : IsUnit P.leadingCoeff)
    (hs : Squarefree (P.map (residue a))) :
    Squarefree (AdjoinRoot.of P a) := by
  have := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have hi := AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp hd).ne'
  apply IsRadical.squarefree ((map_ne_zero_iff _ hi).mpr ha.ne_zero)
  intro n x hx
  rw [scalar_dvd_iff_components ha hu hs] at hx ⊢
  intro h
  have := AdjoinRoot.isDomain_of_prime h.property.2.1.prime
  exact eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hx h : componentMap h x ^ n = 0)

/-- Clearing denominators supplies a function vanishing on one
component and nonzero on any other chosen component. -/
theorem distinguish_components (ha : Prime a)
    {h j : components P a} (hne : h ≠ j) :
    ∃ b : AdjoinRoot P, componentMap h b = 0 ∧ componentMap j b ≠ 0 := by
  have := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  obtain ⟨b, c, hc, hb⟩ := clear_residue_polynomial ha h.val
  refine ⟨AdjoinRoot.mk P b, ?_, ?_⟩
  · rw [componentMap_mk, AdjoinRoot.mk_eq_zero, ← hb]
    exact dvd_mul_right _ _
  · rw [ne_eq, componentMap_mk, AdjoinRoot.mk_eq_zero, ← hb]
    have hunit := (isUnit_iff_ne_zero.mpr (mt (residue_kernel ha c).mp hc)).map C
    rw [hunit.dvd_mul_right]
    exact fun hd ↦ hne (Subtype.ext (eq_of_monic_of_associated h.property.1 j.property.1
      (j.property.2.1.associated_of_dvd h.property.2.1 hd).symm))

theorem component_annihilator (ha : Prime a) (hu : IsUnit P.leadingCoeff)
    (hs : Squarefree (P.map (residue a))) (h : components P a)
    (x : AdjoinRoot P) (hx : componentMap h x = 0) :
    ∃ y : AdjoinRoot P, componentMap h y ≠ 0 ∧ AdjoinRoot.of P a ∣ x * y := by
  have := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [componentMap_mk, AdjoinRoot.mk_eq_zero] at hx
  obtain ⟨q, hq⟩ := h.property.2.2
  obtain ⟨d, c, hc, hd⟩ := clear_residue_polynomial ha q
  refine ⟨AdjoinRoot.mk P d, ?_, ?_⟩
  · rw [ne_eq, componentMap_mk, AdjoinRoot.mk_eq_zero, ← hd]
    have hunit := (isUnit_iff_ne_zero.mpr (mt (residue_kernel ha c).mp hc)).map C
    rw [hunit.dvd_mul_right]
    rw [hq, squarefree_mul_iff] at hs
    exact fun hv ↦ h.property.2.1.not_isUnit (hs.1.isUnit_of_dvd hv)
  · rw [← _root_.map_mul, scalar_dvd_mk_iff ha hu, Polynomial.map_mul, ← hd, hq,
      ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul_right hx _) _

end KorasRussell.PolynomialCover.Splitting
