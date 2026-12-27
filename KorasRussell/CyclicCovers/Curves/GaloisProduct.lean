module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# A norm factor for an algebraic extension of a residue field

Let a prime polynomial P over k have residue field R at its generic point.
For a finite separable extension F/k embedded in R, the generic point over
F has a prime equation q. The product of its conjugates equals P up to a
scalar. The other conjugates do not vanish at this point, so no multiplicity
is lost in the product.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace KorasRussell.PolynomialCover.Curves

variable {ι k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
  [FiniteDimensional k F]

/-- Product over all embeddings of a finite extension. -/
def conjugateProduct (k Ω : Type*) [Field k] [Field Ω] [Algebra k F] [Algebra k Ω]
    [FiniteDimensional k F] (q : MvPolynomial ι F) : MvPolynomial ι Ω :=
  ∏ σ : F →ₐ[k] Ω, map σ.toRingHom q

theorem conjugateProduct_mul (q r : MvPolynomial ι F) :
    conjugateProduct k Ω (q * r) = conjugateProduct k Ω q * conjugateProduct k Ω r := by
  simp only [conjugateProduct, map_mul, Finset.prod_mul_distrib]

theorem conjugateProduct_base (P : MvPolynomial ι k) :
    conjugateProduct k Ω (map (algebraMap k F) P) =
      map (algebraMap k Ω) P ^ Fintype.card (F →ₐ[k] Ω) := by
  have H (σ : F →ₐ[k] Ω) : σ.toRingHom.comp (algebraMap k F) = algebraMap k Ω :=
    RingHom.ext σ.commutes
  simp only [conjugateProduct, map_map, H, Finset.prod_const, Finset.card_univ]

theorem conjugateProduct_fixed (q : MvPolynomial ι F) (e : Ω ≃ₐ[k] Ω) :
    map e.toRingEquiv.toRingHom (conjugateProduct k Ω q) = conjugateProduct k Ω q := by
  let E : (F →ₐ[k] Ω) ≃ (F →ₐ[k] Ω) :=
    ⟨fun σ ↦ e.toAlgHom.comp σ, fun σ ↦ e.symm.toAlgHom.comp σ,
      fun σ ↦ AlgHom.ext fun x ↦ e.symm_apply_apply (σ x),
      fun σ ↦ AlgHom.ext fun x ↦ e.apply_symm_apply (σ x)⟩
  rw [conjugateProduct, map_prod]
  simp only [map_map]
  exact Equiv.prod_comp E (fun σ ↦ map σ.toRingHom q)

theorem conjugateProduct_descends [IsGalois k Ω] (q : MvPolynomial ι F) :
    ∃ r : MvPolynomial ι k, map (algebraMap k Ω) r = conjugateProduct k Ω q := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro x hx
  obtain ⟨i, -, rfl⟩ := mem_coeffs_iff.mp hx
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro e
  have H := congrArg (fun p : MvPolynomial ι Ω ↦ p.coeff i) (conjugateProduct_fixed q e)
  rw [coeff_map] at H
  exact H

/-- A prime kernel over a principal prime remains principal after an
integral extension to a factorial domain. -/
theorem principal_kernel {A B R : Type*} [CommRing A] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Field R] [Algebra A B] [Algebra.IsIntegral A B]
    (P : A) (χ : B →+* R) (hP : algebraMap A B P ≠ 0)
    (hk : ∀ a, χ (algebraMap A B a) = 0 ↔ P ∣ a) :
    ∃ q : B, Prime q ∧ ∀ a, χ a = 0 ↔ q ∣ a := by
  have H (a : B) : a ≠ 0 → χ a = 0 → ∃ q, Prime q ∧ q ∣ a ∧ χ q = 0 := by
    induction a using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h ↦ (h rfl).elim
    | h₂ a hu => exact fun _ h ↦ ((hu.map χ).ne_zero h).elim
    | h₃ a p ha hp ih =>
      intro _ h
      rw [map_mul, mul_eq_zero] at h
      rcases h with h | h
      · exact ⟨p,hp,dvd_mul_right _ _,h⟩
      obtain ⟨q,hq,hd,hq'⟩ := ih ha h
      exact ⟨q,hq,hd.trans (dvd_mul_left _ _),hq'⟩
  obtain ⟨q,hq,hd,hq'⟩ := H _ hP ((hk P).mpr dvd_rfl)
  let I := Ideal.span {q}
  have hi : I.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hs : I ≤ RingHom.ker χ := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq')
  have he : I = RingHom.ker χ := by
    by_contra hn
    apply (Ideal.IsIntegral.under_lt_under (R := A) (hs.lt_of_ne hn)).not_ge
    intro x hx
    exact Ideal.mem_span_singleton.mpr (hd.trans (_root_.map_dvd _ ((hk x).mp hx)))
  refine ⟨q,hq,fun a ↦ ?_⟩
  rw [← RingHom.mem_ker, ← he, Ideal.mem_span_singleton]

theorem conjugateProduct_divides [IsGalois k Ω] {P H : MvPolynomial ι k}
    {q : MvPolynomial ι F} (h : q ∣ map (algebraMap k F) P)
    (he : map (algebraMap k Ω) H = conjugateProduct k Ω q) :
    H ∣ P ^ Fintype.card (F →ₐ[k] Ω) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨B,hB⟩ := conjugateProduct_descends (k := k) (Ω := Ω) r
  refine ⟨B, map_injective _ (algebraMap k Ω).injective ?_⟩
  rw [map_pow, map_mul, he, hB, ← conjugateProduct_mul, ← hr, conjugateProduct_base]

/-- Detect multiplicity one by a point lying on a single conjugate. -/
theorem conjugateProduct_simple [IsGalois k Ω] {M : Type*} [Field M]
    {P : MvPolynomial ι k} (hP : Prime P) {q : MvPolynomial ι F}
    (hd : q ∣ map (algebraMap k F) P)
    (φ : MvPolynomial ι Ω →+* M) (σ₀ : F →ₐ[k] Ω)
    (hφ : ∀ σ : F →ₐ[k] Ω, φ (map σ.toRingHom q) = 0 ↔ σ = σ₀) :
    ∃ c : k, c ≠ 0 ∧ conjugateProduct k Ω q = map (algebraMap k Ω) (C c * P) := by
  classical
  obtain ⟨H,hH⟩ := conjugateProduct_descends (k := k) (Ω := Ω) q
  obtain ⟨m, -, hm⟩ := (dvd_prime_pow hP _).mp (conjugateProduct_divides hd hH)
  have he : map σ₀.toRingHom q ∣ map (algebraMap k Ω) P := by
    have H := _root_.map_dvd (map σ₀.toRingHom) hd
    rwa [map_map, (show σ₀.toRingHom.comp (algebraMap k F) = algebraMap k Ω
      from RingHom.ext σ₀.commutes)] at H
  let a := fun σ : F →ₐ[k] Ω ↦ map σ.toRingHom q
  let B := ∏ σ ∈ Finset.univ.erase σ₀, a σ
  have hb : φ B ≠ 0 := by
    rw [show B = _ from rfl, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun σ hσ ↦ mt (hφ σ).mp (Finset.mem_erase.mp hσ).1
  have hz : φ (a σ₀) = 0 := (hφ σ₀).mpr rfl
  have hdiv : φ (map (algebraMap k Ω) P) = 0 := by
    have H := _root_.map_dvd φ he
    rwa [(hφ σ₀).mpr rfl, zero_dvd_iff] at H
  have hprod : map (algebraMap k Ω) H = a σ₀ * B :=
    hH.trans (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ _)).symm
  have hm1 : m = 1 := by
    match m with
    | 0 =>
      rw [pow_zero, associated_one_iff_isUnit] at hm
      exfalso
      apply ((hm.map (map (algebraMap k Ω))).map φ).ne_zero
      rw [hprod, map_mul, hz, zero_mul]
    | 1 => rfl
    | m+2 =>
      exfalso
      have hd₂ := _root_.map_dvd (map (algebraMap k Ω)) ((pow_dvd_pow P
        (by omega : 2 ≤ m+2)).trans hm.symm.dvd)
      rw [map_pow, sq, hprod] at hd₂
      have hp₀ : map (algebraMap k Ω) P ≠ 0 :=
        (map_eq_zero_iff _ (map_injective _ (algebraMap k Ω).injective)).not.mpr hP.ne_zero
      have hf := (mul_dvd_mul_iff_left (ne_zero_of_dvd_ne_zero hp₀ he)).mp
        ((mul_dvd_mul_right he _).trans hd₂)
      have H := _root_.map_dvd φ hf
      rw [hdiv, zero_dvd_iff] at H
      exact hb H
  rw [hm1,pow_one] at hm
  obtain ⟨u, hu⟩ := hm.symm
  obtain ⟨c,hc,hc'⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  exact ⟨c,hc.ne_zero,by rw [← hH, ← hu, hc', mul_comm]⟩


attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- The factorisation over a chosen splitting field. Distinct embeddings
are detected by writing their arguments as fractions in the image. -/
theorem norm_factor [IsGalois k Ω] {M R : Type*} [Field R] [Field M]
    [Algebra k R] [Algebra k M] {P : MvPolynomial ι k} (hP : P ≠ 0)
    (χ : MvPolynomial ι k →ₐ[k] R) (hk : ∀ a, χ a = 0 ↔ P ∣ a)
    (hfrac : ∀ x : R, ∃ a b, χ b ≠ 0 ∧ χ b * x = χ a)
    (i : Ω →ₐ[k] M) (j : R →ₐ[k] M) (s : F →ₐ[k] R)
    (σ₀ : F →ₐ[k] Ω) (hs : ∀ x, i (σ₀ x) = j (s x)) :
    ∃ (q : MvPolynomial ι F) (c : k), c ≠ 0 ∧
      conjugateProduct k Ω q = map (algebraMap k Ω) (C c * P) := by
  let φ := eval₂Hom i.toRingHom (fun t ↦ j (χ (X t)))
  let A (σ : F →ₐ[k] Ω) := φ.comp (map σ.toRingHom)
  let B : MvPolynomial ι k →+* MvPolynomial ι F := map (algebraMap k F)
  have hB (σ : F →ₐ[k] Ω) : (A σ).comp B = j.toRingHom.comp χ.toRingHom := by
    refine ringHom_ext (fun c ↦ ?_) (fun t ↦ ?_)
    · simp only [A, B, φ, RingHom.comp_apply, map_C, eval₂Hom_C]
      change i (σ (algebraMap k F c)) = j (χ (C c))
      rw [σ.commutes, i.commutes, show C c = algebraMap k (MvPolynomial ι k) c from rfl,
        χ.commutes, j.commutes]
    · simp only [A, B, φ, RingHom.comp_apply, map_X, eval₂Hom_X']
      rfl
  have hval (σ : F →ₐ[k] Ω) (a : MvPolynomial ι k) : A σ (B a) = j (χ a) :=
    DFunLike.congr_fun (hB σ) a
  have hC (σ : F →ₐ[k] Ω) (x : F) : A σ (C x) = i (σ x) := by
    simp only [A,φ,RingHom.comp_apply,map_C,eval₂Hom_C]
    rfl
  have hn : B P ≠ 0 :=
    (map_eq_zero_iff _ (map_injective _ (algebraMap k F).injective)).not.mpr hP
  obtain ⟨q, -, hq⟩ := principal_kernel P (A σ₀) hn (fun a ↦ by
    change A σ₀ (B a) = 0 ↔ _
    rw [hval, map_eq_zero_iff j j.injective, hk])
  have hd : q ∣ B P := (hq _).mp (by rw [hval, (hk _).mpr dvd_rfl, map_zero])
  have hp : Prime P := by
    apply (Ideal.span_singleton_prime hP).mp
    have H : Ideal.span {P} = RingHom.ker χ.toRingHom := by
      ext a
      rw [Ideal.mem_span_singleton, RingHom.mem_ker]
      exact (hk a).symm
    rw [H]
    exact RingHom.ker_isPrime _
  refine ⟨q, conjugateProduct_simple hp hd φ σ₀ ?_⟩
  intro σ
  change A σ q = 0 ↔ σ = σ₀
  refine ⟨fun H ↦ ?_, fun h ↦ h.symm ▸ (hq q).mpr dvd_rfl⟩
  ext x
  obtain ⟨a,b,hb,hab⟩ := hfrac (s x)
  have hdiv : q ∣ B b * C x - B a :=
    (hq _).mp (by rw [map_sub,map_mul,hval,hval,hC,hs,← map_mul,hab,sub_self])
  have hz := _root_.map_dvd (A σ) hdiv
  rw [H,zero_dvd_iff,map_sub,map_mul,hval,hval,hC,sub_eq_zero,← hab,map_mul,← hs] at hz
  exact i.injective (mul_left_cancel₀ ((map_eq_zero_iff j j.injective).not.mpr hb) hz)

end KorasRussell.PolynomialCover.Curves
