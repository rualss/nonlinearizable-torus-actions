module

public import KorasRussell.Cylinders.Linear.PolynomialDescent

/-!
# Opposite divisibilities

On each chosen surface the other divisor is a polynomial in b. At the
exceptional locus this polynomial has zero constant term. In the
normalization of the special fibre this forces divisibility both ways.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
variable {N : Type*} [CommRing N] [Algebra k N]
variable {a b f g : T} {ρ : T[X] →ₐ[k] N} {l : N}

private theorem variable_dvd (P : k[X]) (b : T) :
    b ∣ aeval b P - algebraMap k T (P.coeff 0) := by
  have h := _root_.map_dvd (aeval b) (X_dvd_sub_C (p := P))
  rwa [aeval_X, map_sub, aeval_C] at h

theorem image_dvd {x : T[X]} (h : Exceptional ρ x l)
    (hb : coeffMap ρ f ∣ coeffMap ρ b)
    (hf : Column ρ a b l f) (hg : Column ρ a b l g)
    (P : k[X]) (hP : aeval (reduceAt k f b) P = reduceAt k f g) :
    coeffMap ρ f ∣ coeffMap ρ g := by
  have hz : f ∣ g - aeval b P := by
    apply (reduceAt_zero (k := k)).mp
    rw [map_sub, ← aeval_algHom_apply, hP, sub_self]
  have he := dvd_add (_root_.map_dvd (coeffMap ρ) hz)
    (hb.trans (_root_.map_dvd (coeffMap ρ) (variable_dvd P b)))
  rw [← map_add, sub_add_sub_cancel, map_sub, AlgHom.commutes] at he
  have hl := hf.vanishes.trans he
  rw [dvd_sub_right hg.vanishes] at hl
  have hc : P.coeff 0 = 0 := by
    by_contra hn
    exact h.prime.not_isUnit (isUnit_of_dvd_unit hl ((isUnit_iff_ne_zero.mpr hn).map _))
  rwa [hc, map_zero, sub_zero] at he

variable [IsDomain T] [UniqueFactorizationMonoid T] [Algebra.FiniteType k T]
variable [IsDomain N] [UniqueFactorizationMonoid N] [IsAlgClosed k] [CharZero k]

private theorem column_dvd (h : Exceptional ρ (linear a b) l)
    (ho : HasFibres k N (linear a b)) (ha : a ≠ 0) (ht : Algebra.trdeg k T = 3)
    {D : Derivation k T T} (hn : LND.LocallyNilpotent D) (hne : D ≠ 0) (hfix : D a = 0)
    (hf : Column ρ a b l f) (hg : Column ρ a b l g) :
    coeffMap ρ f ∣ coeffMap ρ g := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  have : IsDomain (Surface f) := surface_domain hf.prime
  have hb : Transcendental k (reduceAt k f b) := by
    intro halg
    obtain ⟨α,hα⟩ := scalar_of_algebraic halg
    exact hf.nonscalar h ha ho α hα.symm
  have h₀ := hf.algebraic h ha ho ht hg.divides hn hne hfix
  obtain ⟨P,hP⟩ := polynomial_descent hb (hf.nonunit h ha ho) (hf.generic h ha ho) h₀
  have hb : coeffMap ρ f ∣ coeffMap ρ b := by
    have hu := dvd_mul_of_dvd_left (_root_.map_dvd (coeffMap ρ) hf.divides) (ρ X)
    rwa [linear_relation h.kernel, map_neg, dvd_neg] at hu
  exact image_dvd h hb hf hg P hP

theorem linear_obstruction (h : Exceptional ρ (linear a b) l)
    (ho : HasFibres k N (linear a b)) (ha : a ≠ 0) (ht : Algebra.trdeg k T = 3)
    {D : Derivation k T[X] T[X]} (hn : LND.LocallyNilpotent D) (hne : D ≠ 0)
    (hfix : D (linear a b) = 0) : False := by
  obtain ⟨δ, hnδ, hneδ, hδ⟩ := leading_on_coefficients ha hfix hn hne
  obtain ⟨f,g,hf,hg,hcop⟩ := columns h ha
  obtain ⟨u,hu⟩ := column_dvd h ho ha ht hnδ hneδ hδ hf hg
  obtain ⟨v,hv⟩ := column_dvd h ho ha ht hnδ hneδ hδ hg hf
  have hi := coeffMap_injective ha h.kernel
  have he : u*v = 1 := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hf.prime.ne_zero)
    rw [← mul_assoc, ← hu, ← hv, mul_one]
  obtain ⟨c, hc⟩ := h.units u (IsUnit.of_mul_eq_one _ he)
  have hfg : f ∣ g := by
    refine ⟨algebraMap k T c, hi ?_⟩
    rw [map_mul, AlgHom.commutes, hc, hu]
  exact hf.prime.not_isUnit (hcop.isUnit_of_dvd hfg)

end KorasRussell.Cylinders.Linear
