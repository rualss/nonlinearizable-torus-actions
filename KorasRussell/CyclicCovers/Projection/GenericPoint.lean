module

public import KorasRussell.CyclicCovers.Splitting.Geometry
public import KorasRussell.CyclicCovers.Splitting.Decomposition
public import KorasRussell.CyclicCovers.ProjectedDegree
public import KorasRussell.CyclicCovers.Projection.Lifting

/-! # The projected divisor and its generic point -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel)
open KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.PolynomialCover.Projection

variable {T L : Type*} [CommRing T] [Field L]

theorem derivative_mem_of_square {I : Ideal T[X]} {g : T[X]} (hg : g ∈ I ^ 2) :
    derivative g ∈ I := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro a ha b hb
    rw [derivative_mul]
    exact I.add_mem (I.mul_mem_left _ hb) (I.mul_mem_right _ ha)
  · intro a b ha hb
    rw [derivative_add]
    exact I.add_mem ha hb

theorem projection_nonzero_of_map [IsDomain T] [CharZero T]
    (I : Ideal T[X]) {g : T[X]} (hg : Prime g) (hn : 0 < g.natDegree)
    (hgI : g ∈ I) (hs : g ∈ I ^ 2) (ρ : T[X] →+* L)
    (hk : RingHom.ker ρ = I) : I.comap C ≠ ⊥ := by
  intro he
  let φ := ρ.comp C
  have hi : Function.Injective φ := (RingHom.injective_iff_ker_eq_bot _).mpr
    ((RingHom.comap_ker ρ C).symm.trans ((congrArg (Ideal.comap C) hk).trans he))
  let ψ : FractionRing T →+* L := IsFractionRing.lift hi
  have hψ : ψ.comp (algebraMap T (FractionRing T)) = φ :=
    RingHom.ext (IsFractionRing.lift_algebraMap hi)
  have : CharZero (FractionRing T) := (RingHom.charZero_iff
    (IsFractionRing.injective T (FractionRing T))).mp inferInstance
  have hsep := (prime_fraction_polynomial hg hn).irreducible.separable.map (f := ψ)
  rw [Polynomial.map_map, hψ] at hsep
  have h0 (a : T[X]) (ha : a ∈ I) : eval (ρ X) (a.map φ) = 0 :=
    (eval_line ρ a).trans (RingHom.mem_ker.mp (hk.symm ▸ ha))
  have h1 := h0 g hgI
  have h2 := h0 (derivative g) (derivative_mem_of_square hs)
  rw [← derivative_map] at h2
  unfold Polynomial.Separable at hsep
  exact (irreducible_X_sub_C (ρ X)).not_isUnit
    (hsep.isUnit_of_dvd' (dvd_iff_isRoot.mpr h1) (dvd_iff_isRoot.mpr h2))

theorem projection_nonzero [IsDomain T] [CharZero T]
    (I : Ideal T[X]) [I.IsPrime] {g : T[X]} (hg : Prime g) (hn : 0 < g.natDegree)
    (hgI : g ∈ I) (hs : g ∈ I ^ 2) : I.comap C ≠ ⊥ := by
  let L := FractionRing (T[X] ⧸ I)
  let ρ := (algebraMap (T[X] ⧸ I) L).comp (Ideal.Quotient.mk I)
  have hk : RingHom.ker ρ = I :=
    (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L)).trans Ideal.mk_ker
  exact projection_nonzero_of_map I hg hn hgI hs ρ hk

/-- The coefficient map extends to the function field of the divisor. -/
theorem extend_residue {f : T} (hf : Prime f) (φ : T →+* L)
    (hk : RingHom.ker φ = Ideal.span {f}) :
    ∃ ψ : FibreField f →+* L, ψ.comp (residue f) = φ := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let I := Ideal.span {f}
  let ρ := Ideal.Quotient.lift I φ (fun a ha ↦ RingHom.mem_ker.mp (hk.symm ▸ ha))
  have hi : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change b ∈ Ideal.span {f}
    rw [← hk]
    exact RingHom.mem_ker.mpr ha
  exact ⟨IsFractionRing.lift hi, RingHom.ext fun a ↦
    (IsFractionRing.lift_algebraMap hi (Ideal.Quotient.mk I a)).trans rfl⟩

theorem polynomial_kernel {F : Type*} [Field F] (ψ : F[X] →+* L)
    (g : F[X]) (hn : g ≠ 0) (hg : ψ g = 0) :
    ∃ h : F[X], h.Monic ∧ Irreducible h ∧ ∀ P, ψ P = 0 ↔ h ∣ P := by
  classical
  obtain ⟨b, hb, _, hz⟩ := prime_divisor_in_kernel ψ hn hg
  let h := normalize b
  have hi : Irreducible h := (associated_normalize b).irreducible hb.irreducible
  have h0 : ψ h = 0 := by
    have hd := _root_.map_dvd ψ (associated_normalize b).dvd
    rw [hz, zero_dvd_iff] at hd
    exact hd
  refine ⟨h, monic_normalize hb.ne_zero, hi, fun P ↦ ⟨fun hP ↦ ?_, fun hP ↦ ?_⟩⟩
  · by_contra hnd
    exact ((hi.coprime_iff_not_dvd.mpr hnd).map ψ).ne_zero_or_ne_zero.elim
      (fun h ↦ h h0) (fun h ↦ h hP)
  · exact zero_dvd_iff.mp (h0 ▸ _root_.map_dvd ψ hP)

theorem projected_equation_of_map (I : Ideal T[X]) (ρ : T[X] →+* L)
    (hk : RingHom.ker ρ = I) {f : T} (hf : Prime f) (hI : I.comap C = Ideal.span {f})
    {g : T[X]} (hg : g ∈ I) (hn : g.map (residue f) ≠ 0) :
    ∃ h : (FibreField f)[X], h.Monic ∧ Irreducible h ∧
      ∀ P : T[X], P ∈ I ↔ h ∣ P.map (residue f) := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hφ : RingHom.ker (ρ.comp C) = Ideal.span {f} :=
    (RingHom.comap_ker ρ C).symm.trans ((congrArg (Ideal.comap C) hk).trans hI)
  obtain ⟨ψ,hψ⟩ := extend_residue hf _ hφ
  let E := eval₂RingHom ψ (ρ X)
  have he (P : T[X]) : E (P.map (residue f)) = ρ P := by
    rw [show E = _ from rfl, coe_eval₂RingHom, eval₂_map, hψ, ← hom_eval₂, eval₂_C_X]
  have h0 : E (g.map (residue f)) = 0 := by rw [he, ← RingHom.mem_ker, hk]; exact hg
  obtain ⟨h,hm,hi,hh⟩ := polynomial_kernel E _ hn h0
  refine ⟨h,hm,hi,fun P ↦ ?_⟩
  rw [← hh, he, ← RingHom.mem_ker, hk]

/-- The nonvertical projection is a prime divisor, and the generic
point of its inverse image on the distinguished locus is defined by a
single monic irreducible polynomial. -/
theorem projected_equation [IsDomain T] [CharZero T] [UniqueFactorizationMonoid T[X]]
    (I : Ideal T[X]) [I.IsPrime] (hb : I.height ≤ 2) (hne : (I.comap C).map C ≠ I)
    {g : T[X]} (hg : Prime g) (hn : 0 < g.natDegree) (hgI : g ∈ I) (hs : g ∈ I ^ 2) :
    ∃ (f : T) (h : (FibreField f)[X]), Prime f ∧ I.comap C = Ideal.span {f} ∧
      h.Monic ∧ Irreducible h ∧ (∀ P : T[X], P ∈ I ↔ h ∣ P.map (residue f)) ∧
      g.map (residue f) ≠ 0 := by
  have hJ := projection_principal I hb hne
  have hg' := not_mem_principal_extension (I.comap C) hJ hg hn
  obtain ⟨f, hf⟩ := hJ
  change I.comap C = Ideal.span {f} at hf
  have hf0 : f ≠ 0 := fun h ↦ projection_nonzero I hg hn hgI hs
    (hf.trans (Ideal.span_singleton_eq_bot.mpr h))
  have hpr : Prime f := (Ideal.span_singleton_prime hf0).mp
    (hf ▸ (inferInstance : (I.comap C).IsPrime))
  have hng : g.map (residue f) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff_C_dvd _ _ (residue_kernel hpr)]
    rwa [hf, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hg'
  let L := FractionRing (T[X] ⧸ I)
  let ρ := (algebraMap (T[X] ⧸ I) L).comp (Ideal.Quotient.mk I)
  have hk : RingHom.ker ρ = I :=
    (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L)).trans Ideal.mk_ker
  obtain ⟨h,hm,hi,hh⟩ := projected_equation_of_map I ρ hk hpr hf hgI hng
  exact ⟨f,h,hpr,hf,hm,hi,hh,hng⟩

end KorasRussell.PolynomialCover.Projection
