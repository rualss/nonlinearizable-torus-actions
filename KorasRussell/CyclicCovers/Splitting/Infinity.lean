module

public import KorasRussell.CyclicCovers.Splitting.Binomial
public import KorasRussell.CyclicCovers.Splitting.Generic

/-! # The number of factors at infinity as a power criterion -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

theorem power_of_fraction {T : Type*} [CommRing T] [IsIntegrallyClosed T] {j : ℕ}
    (hj : 0 < j) {a : T} (h : ∃ c : FractionRing T, c ^ j = algebraMap T _ a) :
    ∃ c : T, c ^ j = a := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨t, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := T) (x := c) hj (by rw [hc]; exact isIntegral_algebraMap)
  exact ⟨t, IsFractionRing.injective T (FractionRing T) (by rwa [_root_.map_pow])⟩

theorem power_quotient_iff {K T : Type*} [Field K] [IsAlgClosed K] [CommRing T]
    [IsDomain T] [IsIntegrallyClosed T] [Algebra K T] {a : T} {b : K} (hb : b ≠ 0)
    {j : ℕ} (hj : 0 < j) :
    (∃ c : FractionRing T, c ^ j =
      algebraMap T (FractionRing T) a / algebraMap K (FractionRing T) b) ↔
      ∃ c : T, c ^ j = a := by
  let L := FractionRing T
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq b hj
  have hn := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb
  constructor
  · rintro ⟨c, hc⟩
    apply power_of_fraction hj
    exact ⟨c * algebraMap K L z, by
      rw [mul_pow, ← _root_.map_pow, hz, hc, div_mul_cancel₀ _ hn]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨algebraMap T L c / algebraMap K L z, by
      rw [div_pow, ← _root_.map_pow, ← _root_.map_pow, hz]⟩

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]

theorem infinity_count [IsDomain T] [IsIntegrallyClosed T]
    (g : T[X]) (Q : K[X]) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree) :
    let s := branchCount Q g
    s ∣ Nat.gcd Q.natDegree g.natDegree ∧
      (∃ c : T, c ^ s = g.leadingCoeff) ∧
      ∀ j : ℕ, j ∣ Nat.gcd Q.natDegree g.natDegree →
        (∃ c : T, c ^ j = g.leadingCoeff) → j ∣ s := by
  let L := FractionRing T
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  have hb := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ)
  have hc := (map_ne_zero_iff _ (algebraMap K L).injective).mpr hb
  have ha := (map_ne_zero_iff _ (IsFractionRing.injective T L)).mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg))
  have hd := Nat.gcd_pos_of_pos_left g.natDegree hQ
  rw [branchCount_eq Q g hQ]
  unfold branches
  rw [natDegree_map, natDegree_map_eq_of_injective (IsFractionRing.injective _ _),
    leadingCoeff_map_of_injective (IsFractionRing.injective _ _),
    leadingCoeff_map_of_injective (algebraMap K (FractionRing T)).injective]
  obtain ⟨hs, he, hm⟩ := binomial_count (algebraMap K L) hd (div_ne_zero ha hc)
  exact ⟨hs, (power_quotient_iff hb (Nat.pos_of_dvd_of_pos hs hd)).mp he,
    fun j hj h ↦ hm j hj ((power_quotient_iff hb (Nat.pos_of_dvd_of_pos hj hd)).mpr h)⟩

/-- The factor count is the greatest common divisor of the degrees for
which the leading coefficient is a corresponding power. -/
theorem branches_at_infinity (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (_he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree) :
    let s := branchCount Q g
    s ∣ Nat.gcd Q.natDegree g.natDegree ∧
      (∃ c : T, c ^ s = g.leadingCoeff) ∧
      ∀ j : ℕ, j ∣ Nat.gcd Q.natDegree g.natDegree →
        (∃ c : T, c ^ j = g.leadingCoeff) → j ∣ s := by
  obtain ⟨hdom, hfac, _⟩ := coefficient_properties p q d k hp hc hd e
  exact infinity_count g Q hg hQ

end KorasRussell.PolynomialCover.Splitting
