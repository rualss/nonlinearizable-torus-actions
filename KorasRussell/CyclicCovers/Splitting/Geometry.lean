module

public import KorasRussell.CyclicCovers.Splitting.Connected
public import KorasRussell.CyclicCovers.Splitting.Smooth

/-! # Smoothness and geometric integrality of the generic curve -/

@[expose] public section

open scoped TensorProduct
open Polynomial
open KorasRussell.Discriminant (marked_translate_prime)

namespace KorasRussell.PolynomialCover.Splitting

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Field L]

/-- Every scalar translate of the right-hand side is separable. This
suffices for smoothness and absolute irreducibility of the curve. -/
theorem geometry_of_separable_shifts (κ : K →+* L) (Q : K[X]) (g : L[X])
    (hQ : 0 < Q.natDegree) (hg : 0 < g.natDegree) (hs : ∀ c : K, (g - C (κ c)).Separable) :
    Algebra.Smooth L (Curve (Q.map κ) g) ∧
      ∀ (E : Type*) [Field E] [Algebra L E], IsDomain (E ⊗[L] Curve (Q.map κ) g) := by
  refine ⟨Curve.smooth _ _ (Curve.gradient_coprime _ _ κ Q hQ rfl hs), ?_⟩
  intro E _ _
  let ρ := algebraMap L E
  let e := Curve.tensorEquiv (Q.map κ) g E
  have : CharZero E := (RingHom.charZero_iff (ρ.comp κ).injective).mp inferInstance
  have hs' (c : K) : (g.map ρ - C ((ρ.comp κ) c)).Separable := by
    have h := (hs c).map (f := ρ)
    rwa [Polynomial.map_sub, map_C] at h
  have hgrad := Curve.gradient_coprime ((Q.map κ).map ρ) (g.map ρ)
    (ρ.comp κ) Q hQ (Polynomial.map_map _ _ _) hs'
  have := Curve.domain _ _ (by rwa [natDegree_map, natDegree_map])
    (by rwa [natDegree_map]) hgrad
  exact Function.Injective.isDomain e e.injective

attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
theorem prime_fraction_polynomial {T : Type*} [CommRing T] [IsDomain T]
    {g : T[X]} (hp : Prime g) (hg : 0 < g.natDegree) :
    Prime (g.map (algebraMap T (FractionRing T))) := by
  have hn := (Polynomial.map_eq_zero_iff (IsFractionRing.injective T (FractionRing T))).not.mpr
    hp.ne_zero
  have hu : ¬ IsUnit (g.map (algebraMap T (FractionRing T))) := by
    intro h
    have hdeg := natDegree_eq_zero_of_isUnit h
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _)] at hdeg
    exact hg.ne' hdeg
  exact map_prime_localization (R := T[X]) (S := (FractionRing T)[X])
    ((nonZeroDivisors T).map C) hp hn hu

/-- The generic curve is smooth and remains integral after extension
to every field over the function field of `T`. -/
theorem generic_curve {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree) :
    Algebra.Smooth (FractionRing T) (GenericCover Q g) ∧
      ∀ (E : Type*) [Field E] [Algebra (FractionRing T) E],
        IsDomain (E ⊗[FractionRing T] GenericCover Q g) := by
  have := (coefficient_properties p q d k hp hc hd e).1
  let L := FractionRing T
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  let ρ := algebraMap T L
  let κ := algebraMap K L
  have hdeg : 0 < (g.map ρ).natDegree := by
    rwa [natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
  apply geometry_of_separable_shifts κ Q (g.map ρ) hQ hdeg
  intro c
  have h := marked_translate_prime p q d k hp hc hd e c
  rw [he, Polynomial.algebraMap_apply] at h
  have hh := prime_fraction_polynomial h (by rwa [natDegree_sub_C])
  rw [Polynomial.map_sub, map_C, ← IsScalarTower.algebraMap_apply] at hh
  exact hh.irreducible.separable

end KorasRussell.PolynomialCover.Splitting
