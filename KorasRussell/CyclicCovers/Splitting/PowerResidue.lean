module

public import KorasRussell.CyclicCovers.Splitting.Infinity

/-! # Powers over the function field of a vertical divisor -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel clear_residue_polynomial)

namespace KorasRussell.PolynomialCover.Splitting

variable {T : Type*} [CommRing T] {f : T}

theorem residue_polynomial_zero (hf : Prime f) (g : T[X]) :
    residue (C f) g = 0 ↔ g.map (residue f) = 0 := by
  rw [residue_kernel (prime_C_iff.mpr hf), map_eq_zero_iff_C_dvd _ _ (residue_kernel hf)]

theorem residue_polynomial_eq (hf : Prime f) (g h : T[X]) :
    residue (C f) g = residue (C f) h ↔ g.map (residue f) = h.map (residue f) := by
  rw [← sub_eq_zero, ← _root_.map_sub, residue_polynomial_zero hf, Polynomial.map_sub,
    sub_eq_zero]

/-- The coefficient inclusion from the function field of the vertical
polynomial ring into the rational function field in `w`. -/
theorem residue_field_map (hf : Prime f) :
    ∃ φ : FibreField (C f) →+* FractionRing ((FibreField f)[X]),
      ∀ a : T[X], φ (residue (C f) a) =
        algebraMap (FibreField f)[X] _ (a.map (residue f)) := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  let I := Ideal.span {C f}
  let B := (FibreField f)[X]
  let L := FractionRing B
  let ψ := (algebraMap B L).comp (mapRingHom (residue f))
  have hk (a : T[X]) : ψ a = 0 ↔ a ∈ I := by
    rw [show ψ a = algebraMap B L (a.map (residue f)) from rfl,
      map_eq_zero_iff _ (IsFractionRing.injective _ _), ← residue_polynomial_zero hf,
      residue_kernel hf', Ideal.mem_span_singleton]
  let ρ := Ideal.Quotient.lift I ψ (fun a h ↦ (hk a).mpr h)
  have hi : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact fun h ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ((hk b).mp h)
  exact ⟨IsFractionRing.lift hi, fun a ↦
    (IsFractionRing.lift_algebraMap hi (Ideal.Quotient.mk I a)).trans rfl⟩

/-- A power in the rational function field already has a polynomial
root over the function field of the divisor. -/
theorem residue_power_iff (hf : Prime f) (g : T[X]) {m : ℕ} (hm : 0 < m) :
    (∃ c : FibreField (C f), c ^ m = residue (C f) g) ↔
      ∃ c : (FibreField f)[X], c ^ m = g.map (residue f) := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨φ, hφ⟩ := residue_field_map hf
    apply power_of_fraction hm
    exact ⟨φ c, by rw [← _root_.map_pow, hc, hφ]⟩
  · rintro ⟨c, hc⟩
    obtain ⟨M, b, hb, hM⟩ := clear_residue_polynomial hf c
    have hn : residue (C f) (C b) ≠ 0 := by
      rw [ne_eq, residue_polynomial_zero hf, map_C, C_eq_zero, residue_kernel hf]
      exact hb
    refine ⟨residue (C f) M / residue (C f) (C b), ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero _ hn), ← _root_.map_pow, ← _root_.map_pow,
      ← _root_.map_mul, residue_polynomial_eq hf, Polynomial.map_pow, Polynomial.map_mul,
      Polynomial.map_pow, map_C, ← hM, mul_pow, hc]

end KorasRussell.PolynomialCover.Splitting
