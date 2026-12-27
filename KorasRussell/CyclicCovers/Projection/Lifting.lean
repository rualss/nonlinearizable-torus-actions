module

public import KorasRussell.CyclicCovers.Projection.Pair
public import KorasRussell.CyclicCovers.ResidueLift
public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import KorasRussell.Discriminant.Residue

/-! # Lifting from the function field of the projection divisor -/

@[expose] public section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel prime_of_kernel)
open KorasRussell.PolynomialCover.Splitting (FibreField)

namespace KorasRussell.PolynomialCover.Projection

variable {T S L : Type*} [CommRing T] [CommRing S] [Field L]

theorem pair_iff_dvd (σ : S →+* L) (hs : Function.Surjective σ) (f : S)
    (hk : ∀ a, σ a = 0 ↔ f ∣ a) (H P : S[X]) :
    P ∈ Ideal.span {C f,H} ↔ H.map σ ∣ P.map σ := by
  rw [Ideal.mem_span_pair]
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, (hk f).mpr dvd_rfl,
      map_zero, mul_zero, zero_add]
    exact dvd_mul_left _ _
  · rintro ⟨b,hb⟩
    obtain ⟨B,rfl⟩ := Polynomial.map_surjective σ hs b
    have hd : C f ∣ P - B * H := by
      rw [← map_eq_zero_iff_C_dvd _ _ hk, Polynomial.map_sub, Polynomial.map_mul, hb, mul_comm,
        sub_self]
    obtain ⟨A,hA⟩ := hd
    exact ⟨A,B, by rw [mul_comm A]; exact (sub_eq_iff_eq_add.mp hA).symm⟩

theorem residue_surjective (f : T) (hf : Prime f) [Algebra T S]
    [(Ideal.span {f}).IsPrime] [IsLocalization.AtPrime S (Ideal.span {f})]
    (σ : S →+* FibreField f) (he : σ.comp (algebraMap T S) = residue f) :
    Function.Surjective σ := by
  let I := Ideal.span {f}
  have hs : ∀ a : T, σ (algebraMap T S a) = residue f a := DFunLike.congr_fun he
  intro r
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (nonZeroDivisors (T ⧸ I)) r
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective b.val
  have hnv : v ∉ I := fun h ↦ nonZeroDivisors.coe_ne_zero b
    (hv.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  let t : I.primeCompl := ⟨v, hnv⟩
  have hn := (residue_kernel hf v).not.mpr (fun h ↦ hnv (Ideal.mem_span_singleton.mpr h))
  refine ⟨IsLocalization.mk' S u t, mul_right_cancel₀ hn ?_⟩
  rw [← hs v, ← _root_.map_mul, IsLocalization.mk'_spec S u t, hs, hs]
  unfold residue
  rw [RingHom.comp_apply, RingHom.comp_apply, hv]
  exact hab.symm

theorem local_power_forbidden {K : Type*} [Field K] [IsDomain S] [Algebra K S]
    {p q d m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (g y z t : S[X]) (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    [UniqueFactorizationMonoid (Pullback (X ^ m : K[X]) g)]
    (σ : S →+* L) (hs : Function.Surjective σ) (f : S)
    (hf : Prime f) (hk : ∀ a, σ a = 0 ↔ f ∣ a)
    (h : L[X]) (hh : Irreducible h)
    (hx : h ∣ g.map σ) (hz : h ∣ z.map σ) (ht : h ∣ t.map σ) :
    ∀ H : L[X], H ^ m ≠ g.map σ := by
  intro H hH
  obtain ⟨F, hF⟩ := Polynomial.map_surjective σ hs h
  obtain ⟨A, hA⟩ := Polynomial.map_surjective σ hs H
  let I := Ideal.span {C f,F}
  have hi (b : S[X]) : b ∈ I ↔ h ∣ b.map σ := by
    rw [show I = _ from rfl, pair_iff_dvd σ hs f hk, hF]
  have hproper : I ≠ ⊤ := by
    rw [ne_eq, Ideal.eq_top_iff_one, hi, Polynomial.map_one]
    exact fun hd ↦ hh.not_isUnit (isUnit_of_dvd_one hd)
  have hnd : ¬ C f ∣ F := by
    rw [← map_eq_zero_iff_C_dvd _ _ hk, hF]
    exact hh.ne_zero
  have hb : A ∈ I := (hi A).mpr (hA.symm ▸ hh.prime.dvd_of_dvd_pow (hH.symm ▸ hx))
  have hg := in_square hp hq hd he ((hi g).mpr hx) ((hi z).mpr hz) ((hi t).mpr ht)
  apply no_power_in_pair (K := K) hm g rfl hproper (prime_C_iff.mpr hf) hnd hg hb
  rw [← map_eq_zero_iff_C_dvd _ _ hk, Polynomial.map_sub, Polynomial.map_pow, hA, hH, sub_self]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization RingHom.ker_isPrime

/-- At the generic point of the projected divisor the marked polynomial
is never a proper power. The field of the point above the divisor may
be a nontrivial extension. -/
theorem power_forbidden {K : Type*} [Field K] [IsDomain T] [Algebra K T]
    {p q d m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (g y z t : T[X]) (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    [UniqueFactorizationMonoid (Pullback (X ^ m : K[X]) g)]
    (f : T) (hf : Prime f)
    (h : (FibreField f)[X]) (hh : Irreducible h)
    (hx : h ∣ g.map (residue f)) (hz : h ∣ z.map (residue f)) (ht : h ∣ t.map (residue f)) :
    ∀ H : (FibreField f)[X], H ^ m ≠ g.map (residue f) := by
  let I := Ideal.span {f}
  have : I.IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let S := Localization.AtPrime I
  let ρ := algebraMap T S
  have hker : RingHom.ker (residue f) = I := by
    ext a
    rw [RingHom.mem_ker, residue_kernel hf, Ideal.mem_span_singleton]
  have : IsLocalization.AtPrime S (RingHom.ker (residue f)) := by
    have heq : (RingHom.ker (residue f)).primeCompl = I.primeCompl := by
      ext a
      rw [Ideal.mem_primeCompl_iff, Ideal.mem_primeCompl_iff, hker]
    unfold IsLocalization.AtPrime
    rw [heq]
    infer_instance
  have hprin : (RingHom.ker (residue f)).IsPrincipal := by rw [hker]; exact ⟨⟨f,rfl⟩⟩
  obtain ⟨σ, b, hσ, hk⟩ := lift_to_kernel_localization (residue f) S hprin
  have hs := residue_surjective f hf σ hσ
  have hb : Prime b := by
    apply prime_of_kernel σ b _ hk
    have hu : b ∣ ρ f := (hk _).mp
      ((DFunLike.congr_fun hσ f).trans ((residue_kernel hf _).mpr dvd_rfl))
    have hi := IsLocalization.injective S I.primeCompl_le_nonZeroDivisors
    exact ne_zero_of_dvd_ne_zero ((map_ne_zero_iff ρ hi).mpr hf.ne_zero) hu
  have : IsScalarTower K T[X] S[X] := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_def, coe_mapRingHom, map_C]
    rfl
  have : UniqueFactorizationMonoid (Pullback (X ^ m : K[X]) (g.map ρ)) :=
    localized_pullback_factorial (I.primeCompl.map C) S[X] _ g
  have hmap (a : T[X]) : (a.map ρ).map σ = a.map (residue f) := by
    rw [Polynomial.map_map, hσ]
  rw [← hmap]
  have he' := congrArg (Polynomial.map ρ) he
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_zero] at he'
  apply local_power_forbidden (K := K) hp hq hd hm _ (y.map ρ) (z.map ρ) (t.map ρ) he'
    σ hs b hb hk h hh
  · rwa [hmap]
  · rwa [hmap]
  · rwa [hmap]

end KorasRussell.PolynomialCover.Projection
