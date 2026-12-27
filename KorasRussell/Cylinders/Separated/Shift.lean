module

public import KorasRussell.Cylinders.Separated.Coefficients
public import KorasRussell.Cylinders.Separated.Correspondence

/-!
# Translation in the normal test ring

All expressions remain polynomial even when the target has nilpotents.
If a power vanishes and the constant term is zero, the same power of
the linear coefficient vanishes.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {T R : Type*} [CommRing T] [CommRing R]

def shift (φ : T[X] →+* R) : T[X] →+* R[X] :=
  (compRingHom (X + C (φ X))).comp (mapRingHom (φ.comp C))

theorem shift_apply (φ : T[X] →+* R) (F : T[X]) :
    shift φ F = (F.map (φ.comp C)).comp (X + C (φ X)) := rfl

theorem shift_C (φ : T[X] →+* R) (c : T) : shift φ (C c) = C (φ (C c)) := by
  rw [shift_apply, map_C, C_comp]
  rfl

theorem shift_zero (φ : T[X] →+* R) (F : T[X]) : (shift φ F).coeff 0 = φ F := by
  rw [coeff_zero_eq_eval_zero, shift_apply, eval_comp, eval_add, eval_X, eval_C,
    zero_add, eval_coeff]

theorem shift_one (φ : T[X] →+* R) (F : T[X]) :
    (shift φ F).coeff 1 = φ (derivative F) := by
  have he : derivative (shift φ F) = shift φ (derivative F) := by
    rw [shift_apply, derivative_comp, derivative_X_add_C, one_mul, derivative_map, shift_apply]
  have h := congrArg (fun P : R[X] => P.coeff 0) he
  rw [coeff_derivative, zero_add, Nat.cast_zero, zero_add, mul_one, shift_zero] at h
  exact h

theorem shift_dvd (φ : T[X] →+* R) {F : T[X]} {r : R}
    (h : ∀ i, r ∣ φ (C (F.coeff i))) : C r ∣ shift φ F := by
  have hd : C r ∣ F.map (φ.comp C) := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    rw [coeff_map]
    exact h i
  obtain ⟨G, hG⟩ := hd
  rw [shift_apply, hG, mul_comp, C_comp]
  exact dvd_mul_right _ _

theorem coeff_power_zero {F : R[X]} {p : ℕ} (h : F^p = 0) (h₀ : F.coeff 0 = 0) :
    (F.coeff 1)^p = 0 := by
  obtain ⟨G,rfl⟩ := X_dvd_iff.mpr h₀
  rw [mul_pow] at h
  have he : G^p = 0 := (monic_X.pow p).isRegular.left (h.trans (mul_zero _).symm)
  rw [show (1 : ℕ) = 0+1 by rfl, coeff_X_mul, coeff_zero_eq_eval_zero,
    ← eval_pow, he, eval_zero]

end KorasRussell.Cylinders.Separated
