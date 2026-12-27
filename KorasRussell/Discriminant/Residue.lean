module

public import KorasRussell.Discriminant.Definitions
public import KorasRussell.Discriminant.PellDescent
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Localization.Algebra

/-!
# Splitting over the function field of a divisor

For a prime element `f` in the coefficient ring, the corresponding scalar
is prime in the double cover precisely when the reduction of the defining
polynomial is nonsquare over the function field of `f=0`.
-/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Discriminant

section Integral

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
theorem square_of_fraction [IsIntegrallyClosed R] {a : R}
    (h : IsSquare (algebraMap R (FractionRing R) a)) : IsSquare a := by
  obtain ⟨b, hb⟩ := h.exists_sq _
  obtain ⟨c, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (x := b) (by decide : 0 < 2) (by rw [← hb]; exact isIntegral_algebraMap)
  exact (isSquare_iff_exists_sq a).mpr ⟨c, IsFractionRing.injective R (FractionRing R)
    (by rw [map_pow, hb])⟩

theorem domain_of_nonsquare [UniqueFactorizationMonoid R] {a : R} (ha : ¬ IsSquare a) :
    IsDomain (Double a) := by
  have hirr : Irreducible (X ^ 2 - C a) := by
    apply Polynomial.Monic.irreducible_of_irreducible_map (algebraMap R (FractionRing R))
      _ (monic_X_pow_sub_C _ (by decide : (2 : ℕ) ≠ 0))
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦
      ha (square_of_fraction ((isSquare_iff_exists_sq _).mpr ⟨b, hb.symm⟩))
  have := AdjoinRoot.isDomain_of_prime hirr.prime
  exact Function.Injective.isDomain (doubleEquiv a).symm (doubleEquiv a).symm.injective

end Integral

section Kernel

variable {R S : Type*} [CommRing R] [CommRing S]

theorem prime_of_kernel [IsDomain S] (f : R →+* S) (a : R) (ha : a ≠ 0)
    (hk : ∀ b, f b = 0 ↔ a ∣ b) : Prime a := by
  refine ⟨ha, fun hu ↦ ?_, fun x y h ↦ ?_⟩
  · exact one_ne_zero ((map_one f).symm.trans ((hk _).mpr hu.dvd))
  · rwa [← hk, ← hk, ← mul_eq_zero, ← map_mul, hk]

theorem prime_of_nonsquare [IsDomain S] [UniqueFactorizationMonoid S]
    (φ : R →+* S) {a P : R} (ha : a ≠ 0)
    (hk : ∀ b, φ b = 0 ↔ a ∣ b) (hP : ¬ IsSquare (φ P)) :
    Prime (algebraMap R (Double P) a) := by
  have : IsDomain (QuadraticAlgebra S (φ P) (φ 0)) := by
    rw [map_zero]
    exact domain_of_nonsquare hP
  apply prime_of_kernel (QuadraticAlgebra.mapRingHom φ P 0) _
    ((map_ne_zero_iff _ QuadraticAlgebra.algebraMap_injective).mpr ha)
  intro U
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.algebraMap_dvd_iff]
  exact and_congr (hk U.re) (hk U.im)

end Kernel

variable {T : Type*} [CommRing T] {P : T[X]} {f : T}

theorem not_prime_of_square_witness (M N : T[X])
    (h : C f ∣ M ^ 2 - P * N ^ 2) (hn : ¬ C f ∣ N) :
    ¬ Prime (algebraMap T[X] (Double P) (C f)) := by
  intro hp
  let U : Double P := ⟨M, N⟩
  have hnorm : C f ∣ U.norm := by rw [norm_formula]; exact h
  have hd := _root_.map_dvd (algebraMap T[X] (Double P)) hnorm
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hd
  rcases hp.dvd_or_dvd hd with h' | h'
  · exact hn (QuadraticAlgebra.algebraMap_dvd_iff.mp h').2
  · have := (QuadraticAlgebra.algebraMap_dvd_iff.mp h').2
    rw [QuadraticAlgebra.im_star, dvd_neg] at this
    exact hn this

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
/-- Clear a common denominator of all coefficients. -/
theorem clear_fraction_polynomial [IsDomain T] (U : (FractionRing T)[X]) :
    ∃ (M : T[X]) (a : T), a ≠ 0 ∧
      U * C (algebraMap T (FractionRing T) a) = M.map (algebraMap T (FractionRing T)) := by
  obtain ⟨⟨M, ⟨v, a, ha, rfl⟩⟩, h⟩ := IsLocalization.surj
    ((nonZeroDivisors T).map (C : T →+* T[X])) U
  refine ⟨M, a, nonZeroDivisors.coe_ne_zero ⟨a, ha⟩, ?_⟩
  change U * (C a).map (algebraMap T (FractionRing T)) = M.map _ at h
  rwa [map_C] at h

theorem residue_kernel (hf : Prime f) (b : T) : residue f b = 0 ↔ f ∣ b := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  unfold residue
  rw [RingHom.comp_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _),
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

theorem clear_residue_polynomial (hf : Prime f)
    (U : (FractionRing (T ⧸ Ideal.span {f}))[X]) :
    ∃ (M : T[X]) (a : T), ¬ f ∣ a ∧ U * C (residue f a) = M.map (residue f) := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  obtain ⟨N, b, hb, he⟩ := clear_fraction_polynomial U
  obtain ⟨M, rfl⟩ := Polynomial.map_surjective _ (Ideal.Quotient.mk_surjective
    (I := Ideal.span {f})) N
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Polynomial.map_map] at he
  exact ⟨M, a, fun h ↦ hb (Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr h)), he⟩

/-- The square test in the fraction field of the vertical divisor. -/
theorem squareMod_iff_not_prime (P : T[X]) (hf : Prime f) :
    SquareMod P f ↔ ¬ Prime (algebraMap T[X] (Double P) (C f)) := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  constructor
  · intro hs
    obtain ⟨U, hU⟩ := IsSquare.exists_sq _ hs
    obtain ⟨M, a, ha, hM⟩ := clear_residue_polynomial hf U
    apply not_prime_of_square_witness M (C a)
    · rw [← map_eq_zero_iff_C_dvd _ _ (residue_kernel hf), Polynomial.map_sub,
        Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_pow, map_C, ← hM,
        hU, mul_pow, sub_self]
    · exact fun h ↦ ha (by simpa using _root_.map_dvd (evalRingHom 0) h)
  · intro hn
    by_contra h
    exact hn (prime_of_nonsquare (mapRingHom (residue f)) (C_ne_zero.mpr hf.ne_zero)
      (map_eq_zero_iff_C_dvd _ _ (residue_kernel hf)) h)

end KorasRussell.Discriminant
