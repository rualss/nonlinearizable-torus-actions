module

public import KorasRussell.Discriminant.Residue
public import KorasRussell.Discriminant.PrimitiveNorm

/-!
# Integral norm equations for split divisors

When a scalar prime splits in a factorial double cover, the norm of
either factor is associated to that prime. This gives an integral
polynomial solution of the corresponding norm equation.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

theorem associated_of_factor_square {R : Type*} [CommRing R] [IsDomain R]
    {a b c : R} (ha : Prime a) (hb : ¬ IsUnit b) (hc : ¬ IsUnit c)
    (he : a ^ 2 = b * c) : Associated a b := by
  have hd : a ∣ b * c := he ▸ dvd_pow_self a (by decide : (2 : ℕ) ≠ 0)
  rw [pow_two] at he
  rcases ha.dvd_or_dvd hd with h | h
  · obtain ⟨v, rfl⟩ := h
    rw [mul_assoc, mul_right_inj' ha.ne_zero] at he
    exact (associated_mul_unit_left a v ((ha.irreducible.isUnit_or_isUnit he).resolve_right hc)).symm
  · obtain ⟨v, rfl⟩ := h
    rw [mul_left_comm b, mul_right_inj' ha.ne_zero] at he
    rw [he]
    exact associated_mul_unit_left b v ((ha.irreducible.isUnit_or_isUnit he).resolve_left hb)

variable {T : Type*} [CommRing T] [IsDomain T] {P : T[X]} {f : T}

omit [IsDomain T] in
theorem scalar_nonunit (hf : Prime f) (P : T[X]) :
    ¬ IsUnit (algebraMap T[X] (Double P) (C f)) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.norm_algebraMap, pow_two,
    IsUnit.mul_iff]
  exact fun h ↦ (prime_C_iff.mpr hf).not_isUnit h.1

theorem im_ne_zero_of_prime_norm {U : Double P} (hu : Prime U.norm) : U.im ≠ 0 := by
  intro he
  rw [norm_formula, he, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_zero] at hu
  exact not_irreducible_pow (by decide : (2 : ℕ) ≠ 1) hu.irreducible

theorem not_prime_of_associated_norm (hf : Prime f) {U : Double P}
    (hu : Associated (C f) U.norm) :
    ¬ Prime (algebraMap T[X] (Double P) (C f)) := by
  apply not_prime_of_square_witness U.re U.im
  · rw [← norm_formula]
    exact hu.dvd
  · intro h
    have hr : C f ∣ U.re := by
      apply (prime_C_iff.mpr hf).dvd_of_dvd_pow (n := 2)
      rw [show U.re ^ 2 = U.norm + P * U.im ^ 2 by rw [norm_formula, sub_add_cancel]]
      exact dvd_add hu.dvd (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)
    have hF : algebraMap T[X] (Double P) (C f) ∣ U :=
      QuadraticAlgebra.algebraMap_dvd_iff.mpr ⟨hr, h⟩
    have hd := _root_.map_dvd QuadraticAlgebra.norm hF
    rw [QuadraticAlgebra.norm_algebraMap, pow_two] at hd
    have hd' := hd.trans hu.symm.dvd
    apply (prime_C_iff.mpr hf).not_isUnit
    apply isUnit_of_dvd_one
    exact (mul_dvd_mul_iff_left (C_ne_zero.mpr hf.ne_zero)).mp (by rwa [mul_one])

theorem squareMod_iff_norm [UniqueFactorizationMonoid (Double P)] (hf : Prime f) :
    SquareMod P f ↔ ∃ U : Double P, Associated (C f) U.norm := by
  rw [squareMod_iff_not_prime P hf]
  constructor
  · intro hn
    have h : ¬Irreducible (algebraMap T[X] (Double P) (C f)) := fun h ↦ hn h.prime
    rw [irreducible_iff, and_iff_right (scalar_nonunit hf P)] at h
    push Not at h
    obtain ⟨U, V, he, hu, hv⟩ := h
    have hh := congrArg QuadraticAlgebra.norm he
    rw [QuadraticAlgebra.norm_algebraMap, map_mul] at hh
    exact ⟨U, associated_of_factor_square (prime_C_iff.mpr hf)
      (mt QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hu)
      (mt QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr hv) hh⟩
  · rintro ⟨U, hU⟩
    exact not_prime_of_associated_norm hf hU

/-- Scalar units account for the constant in the integral norm equation. -/
theorem squareMod_iff_normSolution {K : Type*} [Field K] [Algebra K T]
    [UniqueFactorizationMonoid (Double P)] (hf : Prime f)
    (hunit : ∀ a : T, IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K T c = a) :
    SquareMod P f ↔ NormSolution K P f := by
  rw [squareMod_iff_norm hf]
  constructor
  · rintro ⟨U, hU⟩
    have hn := im_ne_zero_of_prime_norm (hU.prime (prime_C_iff.mpr hf))
    obtain ⟨v, hv⟩ := hU
    obtain ⟨a, ha, he⟩ := Polynomial.isUnit_iff.mp v.isUnit
    obtain ⟨c, hc, rfl⟩ := (hunit a).mp ha
    refine ⟨U.re, U.im, c, hn, hc, ?_⟩
    rw [← norm_formula, ← hv, ← he, map_mul, mul_comm]
  · rintro ⟨M, N, c, _, hc, he⟩
    let U : Double P := ⟨M,N⟩
    have hu : U.norm = C (algebraMap K T c * f) := by rw [norm_formula]; exact he
    refine ⟨U, ?_⟩
    rw [hu, map_mul]
    exact associated_unit_mul_right _ _ (((isUnit_iff_ne_zero.mpr hc).map (algebraMap K T)).map C)

end KorasRussell.Discriminant
