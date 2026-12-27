module

public import KorasRussell.Cylinders.Linear.GenericCoprimality
public import KorasRussell.Cylinders.Linear.Clearing
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Prime factors of the slope on ordinary fibres

Clear a power of the slope from each factor of a possible factorization.
Remove the maximal powers of the chosen prime and compare them after
specialization. Coprimality with the other factors forces a unit.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

section Arithmetic

variable {N : Type*} [CommRing N] [IsDomain N] [UniqueFactorizationMonoid N]
variable {F C g h U : N} {r s : ℕ}

private theorem factor_alternative (hF : F ≠ 0) {j : ℕ} (hgh : F^j = g*h)
    (hC : IsRelPrime F C) (hU : IsRelPrime F U)
    (he : F^r * (C*g) = F^s * U) : IsUnit g ∨ F ∣ g := by
  rcases le_or_gt s r with hle | hlt
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
    rw [hm, pow_add, mul_assoc] at he
    have hu := mul_left_cancel₀ (pow_ne_zero _ hF) he
    left
    exact hU.pow_left ⟨h, hgh⟩ (hu ▸ dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hlt
    rw [hm, Nat.add_assoc, pow_add, mul_assoc (F^r)] at he
    have hg := mul_left_cancel₀ (pow_ne_zero _ hF) he
    right
    apply hC.dvd_of_dvd_mul_left
    rw [hg]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _

variable {T : Type*} [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T]

/-- Clearing two complementary factors of a power suffices for the
unit-or-divisibility alternative, even without clearing all elements. -/
theorem cleared_factor (ι : T →+* N) (hi : Function.Injective ι)
    {f a c : T} (hf : Prime f) (ha : a ≠ 0) (hac : a = f^r*c)
    (hs : IsRelPrime (ι f) (ι c)) {j : ℕ} {g h : N} (hgh : ι f ^ j = g*h)
    (h₁ : ∃ (m : ℕ) (u : T), ι a ^ m * g = ι u)
    (h₂ : ∃ (m : ℕ) (u : T), ι a ^ m * h = ι u) : IsUnit g ∨ ι f ∣ g := by
  have hn := (map_ne_zero_iff ι hi).mpr hf.ne_zero
  have han := (map_ne_zero_iff ι hi).mpr ha
  obtain ⟨m,u,hu⟩ := h₁
  obtain ⟨n,v,hv⟩ := h₂
  have hu₀ : u ≠ 0 := by
    apply (map_ne_zero_iff ι hi).mp
    rw [← hu]
    exact mul_ne_zero (pow_ne_zero _ han) (left_ne_zero_of_mul (hgh ▸ pow_ne_zero j hn))
  have he : a^(m+n) * f^j = u*v := by
    apply hi
    rw [map_mul, map_mul, map_pow, map_pow, hgh, ← hu, ← hv, pow_add, mul_mul_mul_comm]
  obtain ⟨w, hw, hwf⟩ := (hf.finiteMultiplicity_iff_ne_zero.mpr hu₀).exists_eq_pow_mul_and_not_dvd
  have hcop := (hf.irreducible.isRelPrime_iff_not_dvd.mpr hwf).symm
  have hd : w ∣ a^(m+n) := by
    apply hcop.pow_right.dvd_of_dvd_mul_right (z := f^j)
    rw [he, hw]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  rw [hac, mul_pow, ← pow_mul] at hd
  have hwc := hcop.pow_right.dvd_of_dvd_mul_left hd
  have hW : IsRelPrime (ι f) (ι w) := by
    apply (hs.pow_right (n := m+n)).of_dvd_right
    rw [← map_pow]
    exact _root_.map_dvd ι hwc
  rw [hac, hw, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul, mul_assoc] at hu
  exact factor_alternative hn hgh hs.pow_right hW hu

theorem prime_of_clear (ι : T →+* N) (hi : Function.Injective ι)
    {f a c : T} (hf : Prime f) (ha : a ≠ 0) (hac : a = f^r*c)
    (hs : IsRelPrime (ι f) (ι c)) (hnu : ¬ IsUnit (ι f))
    (hclear : ∀ x : N, ∃ (m : ℕ) (u : T), ι a ^ m * x = ι u) : Prime (ι f) := by
  have hn := (map_ne_zero_iff ι hi).mpr hf.ne_zero
  apply Irreducible.prime
  refine ⟨hnu, ?_⟩
  intro g h hgh
  rcases cleared_factor ι hi hf ha hac hs ((pow_one _).trans hgh)
      (hclear g) (hclear h) with hu | ⟨z,hz⟩
  · exact Or.inl hu
  right
  apply IsUnit.of_mul_eq_one z
  apply mul_left_cancel₀ hn
  calc ι f * (h*z) = ι f*z*h := by ring
    _ = ι f * 1 := by rw [← hz, ← hgh, mul_one]

end Arithmetic

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]
variable [IsDomain T] {a b f : T} {ρ : T[X] →ₐ[k] N}

theorem nonunit_on_fibre (h : Ordinary ρ (linear a b)) (ha : a ≠ 0) (hf : Prime f) :
    ¬ IsUnit (coeffMap ρ f) := by
  intro hu
  obtain ⟨c, hc⟩ := h.units _ hu
  have hi := coeffMap_injective ha h.kernel
  have he : algebraMap k T c = f := hi (((coeffMap ρ).commutes c).trans hc)
  have hc' : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hf.ne_zero he.symm
  exact hf.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc').map (algebraMap k T))

theorem generic_prime [UniqueFactorizationMonoid T] [IsNoetherianRing T]
    [IsDomain N] [UniqueFactorizationMonoid N]
    (ha : a ≠ 0) (hf : Prime f) (b : T) :
    ∃ S : Set k, S.Finite ∧ ∀ α : k, α ∉ S → ∀ ρ : T[X] →ₐ[k] N,
      Ordinary ρ (linear a b - algebraMap k _ α) → Prime (coeffMap ρ f) := by
  obtain ⟨c, hac, hn⟩ := (hf.finiteMultiplicity_iff_ne_zero.mpr ha).exists_eq_pow_mul_and_not_dvd
  have hfc : ¬ C f ∣ C c := by
    intro h
    apply hn
    simpa using _root_.map_dvd (evalRingHom 0) h
  obtain ⟨S,hS,hs⟩ := generic_coprime (k := k) (N := N) (linear a b)
    (prime_C_iff.mpr hf) hfc
  refine ⟨S,hS,fun α hα τ hτ => ?_⟩
  have h := hτ
  rw [subtract] at h
  have hi := coeffMap_injective ha h.kernel
  have hcop := hs α hα τ hτ ((map_ne_zero_iff _ hi).mpr hf.ne_zero)
  apply prime_of_clear (coeffMap τ).toRingHom hi hf ha hac hcop (nonunit_on_fibre h ha hf)
  intro x
  obtain ⟨P, rfl⟩ := h.surjective x
  exact clear h.kernel P

end KorasRussell.Cylinders.Linear
