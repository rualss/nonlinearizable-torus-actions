module

public import KorasRussell.Discriminant.Minimal

/-! # The polynomial Pell equation over the fraction field -/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

section Normalize

variable {L : Type*} [Field L] [CharZero L]

theorem normalized_solution (P M N : L[X]) (c : L) (hc : c ≠ 0)
    (hm : M ≠ 0) (hn : N ≠ 0) (he : M ^ 2 - P * N ^ 2 = C c) :
    ∃ U V : L[X], V ≠ 0 ∧ U ^ 2 - P * V ^ 2 = 1 := by
  refine ⟨(M ^ 2 + P * N ^ 2) * C c⁻¹, 2 * M * N * C c⁻¹,
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) hn) (C_ne_zero.mpr (inv_ne_zero hc)), ?_⟩
  calc
    _ = ((M ^ 2 - P * N ^ 2) * C c⁻¹) ^ 2 := by ring
    _ = 1 := by rw [he, ← map_mul, mul_inv_cancel₀ hc, map_one, one_pow]

end Normalize

variable {T : Type*} [CommRing T] [IsDomain T] {P : T[X]}

theorem pell_of_norm [CharZero T] [IsDomain (Double P)]
    (hp : 0 < P.natDegree) {U : Double P} (hu : U.im ≠ 0)
    (hn : U.norm.natDegree = 0) : Pell P := by
  let ρ := algebraMap T (FractionRing T)
  have hi := IsFractionRing.injective T (FractionRing T)
  have : CharZero (FractionRing T) := (RingHom.charZero_iff hi).mp inferInstance
  have hr := ne_zero_of_natDegree_gt (norm_re_pos hp hu hn)
  have hc : U.norm.coeff 0 ≠ 0 := by
    intro hz
    exact norm_ne_zero (show U ≠ 0 from fun e ↦ hu (e ▸ rfl))
      ((eq_C_of_natDegree_eq_zero hn).trans (by rw [hz, map_zero]))
  apply normalized_solution (P.map ρ) (U.re.map ρ) (U.im.map ρ) (ρ (U.norm.coeff 0))
    ((map_ne_zero_iff ρ hi).mpr hc) ((Polynomial.map_eq_zero_iff hi).not.mpr hr)
    ((Polynomial.map_eq_zero_iff hi).not.mpr hu)
  rw [← Polynomial.map_pow, ← Polynomial.map_pow, ← Polynomial.map_mul, ← Polynomial.map_sub,
    ← norm_formula, ← map_C, ← eq_C_of_natDegree_eq_zero hn]

/-- Clearing polynomial denominators of a Pell solution gives an
integral element with nonzero constant norm. -/
theorem norm_of_pell (hpell : Pell P) :
    ∃ (U : Double P) (c : T), U.im ≠ 0 ∧ c ≠ 0 ∧ U.norm = C c := by
  obtain ⟨M, N, hn, he⟩ := hpell
  let ρ := algebraMap T (FractionRing T)
  have hi := IsFractionRing.injective T (FractionRing T)
  obtain ⟨A, a, ha, hA⟩ := clear_fraction_polynomial M
  obtain ⟨B, b, hb, hB⟩ := clear_fraction_polynomial N
  have hb' : B ≠ 0 := by
    intro hz
    rw [hz, Polynomial.map_zero] at hB
    exact mul_ne_zero hn (C_ne_zero.mpr ((map_ne_zero_iff ρ hi).mpr hb)) hB
  let U : Double P := ⟨A * C b, B * C a⟩
  refine ⟨U, (a * b) ^ 2, mul_ne_zero hb' (C_ne_zero.mpr ha),
    pow_ne_zero _ (mul_ne_zero ha hb), ?_⟩
  apply Polynomial.map_injective ρ hi
  rw [norm_formula]
  change ((A * C b) ^ 2 - P * (B * C a) ^ 2).map ρ = _
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_mul, map_C, map_C, map_C, ← hA, ← hB,
    map_pow ρ, map_mul ρ, map_pow, map_mul]
  change (M * C (ρ a) * C (ρ b)) ^ 2 - P.map ρ * (N * C (ρ b) * C (ρ a)) ^ 2 = _
  calc
    _ = (M ^ 2 - P.map ρ * N ^ 2) * (C (ρ a) * C (ρ b)) ^ 2 := by ring
    _ = _ := by rw [he, one_mul]

variable [UniqueFactorizationMonoid T] [IsDomain (Double P)]

omit [IsDomain T] in
theorem real_of_dvd_scalar
    (hunit : ∀ a : Double P, IsUnit a → a.im = 0)
    (hpr : ∀ f : T, Prime f → Prime (algebraMap T[X] (Double P) (C f)))
    (c : T) (hc : c ≠ 0) (U : Double P)
    (hd : U ∣ algebraMap T[X] (Double P) (C c)) : U.im = 0 := by
  induction c using UniqueFactorizationMonoid.induction_on_prime generalizing U with
  | h₁ => exact (hc rfl).elim
  | h₂ c hu => exact hunit U (isUnit_of_dvd_unit hd ((hu.map C).map _))
  | h₃ a p ha hp ih =>
    rw [map_mul, map_mul] at hd
    rcases (hpr p hp).left_dvd_or_dvd_right_of_dvd_mul hd with h | h
    · obtain ⟨V, rfl⟩ := h
      rw [mul_dvd_mul_iff_left (hpr p hp).ne_zero] at hd
      rw [QuadraticAlgebra.im_mul, ih ha V hd, QuadraticAlgebra.algebraMap_im]
      simp
    · exact ih ha U h

/-- The existence of a split prime divisor is equivalent to the existence
of a nonconstant solution of the polynomial Pell equation. -/
theorem pell_iff_split [CharZero T] [UniqueFactorizationMonoid (Double P)]
    (hp : 0 < P.natDegree) (hunit : ∀ a : Double P, IsUnit a → a.im = 0) :
    Pell P ↔ ∃ f : T, Prime f ∧ SquareMod P f := by
  constructor
  · intro h
    obtain ⟨U, c, hu, hc, he⟩ := norm_of_pell h
    by_contra! hns
    have hpr (f : T) (hf : Prime f) : Prime (algebraMap T[X] (Double P) (C f)) :=
      by_contra fun hn ↦ hns f hf ((squareMod_iff_not_prime P hf).mpr hn)
    exact hu (real_of_dvd_scalar hunit hpr c hc U
      ⟨star U, by rw [← he, QuadraticAlgebra.algebraMap_norm_eq_mul_star]⟩)
  · rintro ⟨f, hf, hs⟩
    obtain ⟨U, hU⟩ := (squareMod_iff_norm hf).mp hs
    exact pell_of_norm hp (im_ne_zero_of_prime_norm (hU.prime (prime_C_iff.mpr hf)))
      (norm_constant hf hU)

end KorasRussell.Discriminant
