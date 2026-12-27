module

public import KorasRussell.CyclicCovers.ResiduePower

/-! # Lifting a pure multiple root along the projection to the base -/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {T L : Type*} [CommRing T] [Field L]

attribute [local instance] RingHom.ker_isPrime

/-- Every homomorphism to a field extends over the localization at its
kernel. When the kernel is principal, the extended kernel has the same
generator up to the canonical map. -/
theorem lift_to_kernel_localization (φ : T →+* L)
    (S : Type*) [CommRing S] [Algebra T S] [IsLocalization.AtPrime S (RingHom.ker φ)]
    (hp : (RingHom.ker φ).IsPrincipal) :
    ∃ (σ : S →+* L) (f : S),
      σ.comp (algebraMap T S) = φ ∧ (∀ a, σ a = 0 ↔ f ∣ a) := by
  let J := RingHom.ker φ
  have hu : ∀ a : J.primeCompl, IsUnit (φ a) := fun a ↦
    isUnit_iff_ne_zero.mpr (fun he ↦ a.property (RingHom.mem_ker.mpr he))
  let σ : S →+* L := IsLocalization.lift hu
  have hσ : ∀ t, σ (algebraMap T S t) = φ t := IsLocalization.lift_eq hu
  obtain ⟨b, hb⟩ := hp
  change RingHom.ker φ = Ideal.span {b} at hb
  refine ⟨σ, algebraMap T S b, RingHom.ext hσ, fun a ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨t, r⟩, hr⟩ := IsLocalization.surj J.primeCompl a
    have ht : t ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker, ← hσ t, ← hr, map_mul, h, zero_mul]
    rw [hb, Ideal.mem_span_singleton] at ht
    apply (IsLocalization.map_units S r).dvd_mul_right.mp
    rw [hr]
    exact map_dvd _ ht
  · rintro ⟨c, rfl⟩
    have hz : φ b = 0 := RingHom.mem_ker.mp (by rw [hb]; exact Ideal.subset_span (by simp))
    rw [map_mul, hσ, hz, zero_mul]

/-- The two top coefficients give an explicit lift to the local ring.
Characteristic zero enters through the denominator `n`. -/
theorem lift_multiple_root [CharZero L] (φ : T →+* L)
    {S : Type*} [CommRing S] [Algebra T S] [IsLocalization.AtPrime S (RingHom.ker φ)]
    (σ : S →+* L) (hσ : σ.comp (algebraMap T S) = φ)
    {n : ℕ} (hn : 0 < n) (g : T[X]) (a ω : L)
    (hne : g.map φ ≠ 0) (he : g.map φ = C a * (X - C ω) ^ n) :
    ∃ Ω, σ Ω = ω := by
  have ha : a ≠ 0 := by
    intro hz
    rw [he, hz, map_zero, zero_mul] at hne
    exact hne rfl
  have htop : φ (g.coeff n) = a := by
    rw [← coeff_map, he]
    exact (pure_coefficients n hn a ω).1
  have hnext : φ (g.coeff (n - 1)) = -(n : L) * a * ω := by
    rw [← coeff_map, he]
    exact (pure_coefficients n hn a ω).2
  have hu : φ ((n : T) * g.coeff n) ≠ 0 := by
    rw [map_mul, map_natCast, htop]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') ha
  let b : (RingHom.ker φ).primeCompl :=
    ⟨(n : T) * g.coeff n, fun h ↦ hu (RingHom.mem_ker.mp h)⟩
  let c := -g.coeff (n - 1)
  refine ⟨IsLocalization.mk' S c b, ?_⟩
  have hb : φ b ≠ 0 := hu
  apply mul_left_cancel₀ hb
  have hs : ∀ r, σ (algebraMap T S r) = φ r := DFunLike.congr_fun hσ
  rw [← hs b, ← map_mul, IsLocalization.mk'_spec', hs, hs]
  change φ (-g.coeff (n - 1)) = φ ((n : T) * g.coeff n) * ω
  rw [map_neg, hnext, map_mul, map_natCast, htop]
  ring

section Local

variable {K : Type*} [Field K] [IsDomain T] [Algebra K T]

attribute [local instance] Polynomial.algebra Polynomial.isLocalization

/-- A nonzero specialized polynomial on the projected divisor cannot
have degree at most the smaller of two distinct contact orders. -/
theorem degree_gt_contact [CharZero L] (φ : T →+* L)
    (hker : (RingHom.ker φ).IsPrincipal) (ω : L)
    {p q d i j : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d) (hi : 0 < i)
    (hpq : i * p < j * q) (g y z t : T[X])
    [UniqueFactorizationMonoid (Pullback (-(X ^ p : K[X])) g)]
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hg : eval ω (g.map φ) = 0) (hz : eval ω (z.map φ) = 0) (ht : eval ω (t.map φ) = 0)
    (hi' : (X - C ω) ^ i ∣ z.map φ) (hj' : (X - C ω) ^ j ∣ t.map φ)
    (hne : g.map φ ≠ 0) : i * p < (g.map φ).natDegree := by
  by_contra! hle
  have her := congrArg (Polynomial.map φ) he
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_zero] at her
  have hshape := branch_shape hpq hd _ _ _ _ ω her hg hi' hj' hne hle
  let J := RingHom.ker φ
  let S := Localization.AtPrime J
  obtain ⟨σ, f, hσ, hk⟩ := lift_to_kernel_localization φ S hker
  have hn := Nat.mul_pos hi (show 0 < p by omega)
  obtain ⟨Ω, hΩ⟩ := lift_multiple_root φ σ hσ hn g _ ω hne hshape
  let ρ := algebraMap T S
  have hmap : ∀ a : T[X], (a.map ρ).map σ = a.map φ := by
    intro a
    rw [Polynomial.map_map, hσ]
  have : IsScalarTower K T[X] S[X] := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply,
      Polynomial.algebraMap_def, coe_mapRingHom, map_C]
    rfl
  have hu : UniqueFactorizationMonoid (Pullback (-(X ^ p : K[X])) (g.map ρ)) :=
    localized_pullback_factorial (J.primeCompl.map C) S[X] (-(X ^ p : K[X])) g
  apply no_pure_branch (K := K) (i := i) hp hq hd (g.map ρ) (y.map ρ) (z.map ρ) (t.map ρ)
    σ f hk Ω ω hΩ
  · simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_zero] using congrArg (Polynomial.map ρ) he
  · rwa [hmap]
  · rwa [hmap]
  · rwa [hmap]
  · rwa [hmap, hmap]

end Local
end KorasRussell.PolynomialCover
