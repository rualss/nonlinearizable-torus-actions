module

public import KorasRussell.Actions.Regular
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Krull dimension of affine domains

We use going up and incomparability to transport coheights along an
integral map. Noether normalization then identifies the Krull dimension
of a finitely generated domain with the transcendence degree.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open MvPolynomial

theorem dimension_integral (A B : Type*) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] (hi : Function.Injective (algebraMap A B)) :
    ringKrullDim B = ringKrullDim A := by
  let f := PrimeSpectrum.comap (algebraMap A B)
  have hs : StrictMono f := by
    intro I J h
    exact Ideal.IsIntegral.under_lt_under (R := A) (show I.asIdeal < J.asIdeal from h)
  have hu (I : PrimeSpectrum B) (P : PrimeSpectrum A) (h : f I < P) :
      ∃ J : PrimeSpectrum B, I < J ∧ f J = P := by
    obtain ⟨Q,hQ,hQp,he⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P.asIdeal I.asIdeal h.le
    let J : PrimeSpectrum B := ⟨Q,hQp⟩
    have e : f J = P := PrimeSpectrum.ext he
    refine ⟨J, lt_of_le_of_ne hQ ?_, e⟩
    intro he'
    exact h.ne ((congrArg f he').trans e)
  have hb : f ⊥ = ⊥ := by
    apply PrimeSpectrum.ext
    rw [show f = _ from rfl,PrimeSpectrum.comap_asIdeal,PrimeSpectrum.asIdeal_bot,
      Ideal.comap_bot_of_injective _ hi,PrimeSpectrum.asIdeal_bot]
  have hc := Order.coheight_eq_of_strictMono f hs hu ⊥
  rw [hb] at hc
  rw [ringKrullDim,ringKrullDim,← Order.coheight_bot_eq_krullDim,← Order.coheight_bot_eq_krullDim,hc]

theorem dimension_domain (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] {n : ℕ} (ht : Algebra.trdeg k A = ↑n) : ringKrullDim A = ↑n := by
  obtain ⟨s,g,hg,hi⟩ := exists_integral_inj_algHom_of_fg k A
  let P := MvPolynomial (Fin s) k
  let : Algebra P A := g.toRingHom.toAlgebra
  have : IsScalarTower k P A := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have : Algebra.IsIntegral P A := ⟨hi⟩
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective P A).mpr hg
  rw [← trdeg_add_eq k P, trdeg_eq_zero (R := P),add_zero] at ht
  have hn : s = n := by
    simpa [P,Cardinal.mk_fintype] using ht
  subst s
  rw [dimension_integral (MvPolynomial (Fin n) k) A hg]
  simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem dimension_generated {k K : Type} [Field k] [Field K] [Algebra k K] {s : Set K}
    (hs : s.Finite) {n : ℕ} (ht : Algebra.trdeg k (IntermediateField.adjoin k s) = ↑n) :
    ringKrullDim (Algebra.adjoin k s) = ↑n := by
  have := Algebra.FiniteType.adjoin_of_finite (R := k) hs
  rw [← trdeg_add_eq k (Algebra.adjoin k s),trdeg_eq_zero (R := Algebra.adjoin k s),add_zero] at ht
  exact dimension_domain k _ ht

end KorasRussell.Actions
