module

public import KorasRussell.Discriminant.Generator

/-! # The norm-one subgroup of the generic quadratic units -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.Discriminant

theorem scalar_parity {L : Type*} [Field L] (b δ : Lˣ) (z : ℤ)
    (hδ : ¬ IsSquare δ.val) (h : b ^ 2 * δ ^ z = 1) :
    ∃ r : ℤ, z = 2 * r ∧ (b * δ ^ r = 1 ∨ b * δ ^ r = -1) := by
  rcases Int.even_or_odd z with ⟨r, hr⟩ | ⟨r, hr⟩
  · have he : (b * δ ^ r) ^ 2 = 1 := by rw [mul_pow, pow_two (δ ^ r), ← zpow_add, ← hr, h]
    refine ⟨r, by omega, ?_⟩
    have hu : (b * δ ^ r).val ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, he, Units.val_one]
    exact (sq_eq_one_iff.mp hu).imp Units.ext Units.ext
  · have he : (b * δ ^ r) ^ 2 * δ = 1 := by
      rw [mul_pow, pow_two (δ ^ r), ← zpow_add, mul_assoc (b ^ 2),
        ← zpow_add_one, show r + r + 1 = z by omega, h]
    have hδ' : δ = ((b * δ ^ r)⁻¹) ^ 2 := by rw [inv_pow]; exact eq_inv_of_mul_eq_one_right he
    exact (hδ ((isSquare_iff_exists_sq _).mpr ⟨((b * δ ^ r)⁻¹).val, by
      rw [← Units.val_pow_eq_pow_val, ← hδ']⟩)).elim

variable {T : Type*} [CommRing T] (P : T[X])

def unitNorm : (GenericDouble P)ˣ →* (FractionRing T)[X]ˣ :=
  Units.map QuadraticAlgebra.norm

def constUnit (T : Type*) [CommRing T] : (FractionRing T)ˣ →* (FractionRing T)[X]ˣ :=
  Units.map C.toMonoidHom

theorem constUnit_injective : Function.Injective (constUnit T) := by
  intro a b h
  exact Units.ext (C_injective (congrArg Units.val h))

theorem norm_scalarUnit (b : (FractionRing T)ˣ) :
    unitNorm P (scalarUnit P b) = constUnit T (b ^ 2) := by
  apply Units.ext
  change QuadraticAlgebra.norm (algebraMap (FractionRing T)[X] (GenericDouble P) (C b.val)) =
    C (b ^ 2).val
  rw [QuadraticAlgebra.norm_algebraMap, Units.val_pow_eq_pow_val, _root_.map_pow]

theorem norm_one_iff (W : (GenericDouble P)ˣ) :
    W.val.norm = 1 ↔ unitNorm P W = 1 :=
  ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩

private theorem divide_power {G : Type*} [CommGroup G] (a b c : G) (r : ℤ) :
    a * (b ^ 2) ^ r = a * c ^ r * (b ^ 2 / c) ^ r := by
  rw [div_zpow, mul_assoc, mul_div_cancel]

theorem norm_one_classification [IsDomain T]
    (V : (GenericDouble P)ˣ) (δ : (FractionRing T)ˣ)
    (hv : V.val.norm = C δ.val) (hδ : ¬ IsSquare δ.val)
    (hgen : ∀ W : (GenericDouble P)ˣ, ∃ (b : (FractionRing T)ˣ) (n : ℤ),
      W = scalarUnit P b * V ^ n)
    (W : (GenericDouble P)ˣ) :
    W.val.norm = 1 ↔
      ∃ n : ℤ, W = (V ^ 2 / scalarUnit P δ) ^ n ∨ W = -(V ^ 2 / scalarUnit P δ) ^ n := by
  have he : unitNorm P V = constUnit T δ := Units.ext hv
  have hz : unitNorm P (V ^ 2 / scalarUnit P δ) = 1 := by
    rw [_root_.map_div, _root_.map_pow, he, norm_scalarUnit, _root_.map_pow, div_self']
  constructor
  · intro hn
    obtain ⟨b, z, rfl⟩ := hgen W
    rw [norm_one_iff, _root_.map_mul, norm_scalarUnit, map_zpow, he, ← map_zpow,
      ← _root_.map_mul, ← map_one (constUnit T), (constUnit_injective (T := T)).eq_iff] at hn
    obtain ⟨r, hr, hsign⟩ := scalar_parity b δ z hδ hn
    have hh : scalarUnit P b * V ^ z =
        scalarUnit P (b * δ ^ r) * (V ^ 2 / scalarUnit P δ) ^ r := by
      rw [hr, zpow_mul, zpow_ofNat, _root_.map_mul, map_zpow]
      exact divide_power (scalarUnit P b) V (scalarUnit P δ) r
    refine ⟨r, ?_⟩
    rcases hsign with hs | hs
    · left
      rw [hh, hs, map_one, one_mul]
    · right
      have hm : scalarUnit P (-1) = -1 := by
        apply Units.ext
        change algebraMap (FractionRing T) (GenericDouble P) (-1) = -1
        rw [_root_.map_neg, map_one]
      rw [hh, hs, hm]
      apply Units.ext
      rw [Units.val_mul, Units.val_neg, Units.val_one, Units.val_neg, neg_one_mul]
  · rintro ⟨r, rfl | rfl⟩
    · rw [norm_one_iff, map_zpow, hz, one_zpow]
    · rw [Units.val_neg, QuadraticAlgebra.norm_neg, norm_one_iff, map_zpow, hz, one_zpow]

end KorasRussell.Discriminant
