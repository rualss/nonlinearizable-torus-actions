module

public import KorasRussell.RelativeCancellation.PolynomialPair

/-!
# Changing the correction term in the marked pair

A change from G to G + F H is induced by a shear in y, with z adjusted
by a polynomial divided difference. The shear preserves U and carries
both the middle coordinate and the second mark to the new ones.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Model

variable {k : Type*} [Field k] (m : ℕ) (H : Plane k)

def shiftValue : Three k := aeval ![X 0, u k m] H

def shift : Three k →ₐ[k] Three k :=
  let p := shiftValue m H
  let y := X 1 + X 0 * p
  aeval ![X 0, y, X 2 + p * difference m y (X 1)]

theorem shift_x : shift m H (X 0) = X 0 := by rw [shift, aeval_X]; rfl

theorem shift_y : shift m H (X 1) = X 1 + X 0 * shiftValue m H := by
  rw [shift, aeval_X]; rfl

theorem shift_u : shift m H (u k m) = u k m := by
  let p := shiftValue m H
  let y := X 1 + X 0 * p
  have hh : difference m y (X 1) * (X 0 * p) = y^m - X 1^m := by
    have he := geom_sum₂_mul y (X 1) m
    rw [show y - X 1 = X 0*p from add_sub_cancel_left _ _] at he
    exact he
  rw [map_u, shift_x, shift_y, first, shift, aeval_X]
  change X 0 * (X 2 + p * difference m y (X 1)) - y^m = X 0 * X 2 - X 1^m
  linear_combination hh

theorem shift_eval (G : Plane k) :
    shift m H (shiftValue m G) = shiftValue m G := by
  unfold shiftValue
  rw [comp_aeval_apply]
  have h : (fun i : Fin 2 => shift m H (![X 0, u k m] i)) = ![X 0, u k m] := by
    funext i
    fin_cases i
    · exact shift_x _ _
    · exact shift_u _ _
  rw [h]

theorem shift_inverse : (shift m H).comp (shift m (-H)) = AlgHom.id k _ := by
  let φ := (shift m H).comp (shift m (-H))
  have hx : φ (X 0) = X 0 := by rw [AlgHom.comp_apply, shift_x, shift_x]
  have hy : φ (X 1) = X 1 := by
    have h : shiftValue m (-H) = -shiftValue m H := map_neg _ _
    rw [AlgHom.comp_apply, shift_y, map_add, map_mul, shift_x, shift_y, h, map_neg, shift_eval]
    ring
  have hz : φ (X 2) = X 2 := by
    have hu : φ (u k m) = u k m := by rw [AlgHom.comp_apply, shift_u, shift_u]
    rw [map_u, hx, hy, u, first, first, sub_left_inj] at hu
    exact mul_left_cancel₀ (X_ne_zero _) hu
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

def shear : Three k ≃ₐ[k] Three k :=
  AlgEquiv.ofAlgHom (shift m H) (shift m (-H)) (shift_inverse m H)
    (by simpa only [neg_neg] using shift_inverse m (-H))

theorem shear_u : shear m H (u k m) = u k m := shift_u m H

theorem shear_s (F : Polynomial k) (G : Plane k) :
    shear m H (s m F G) = s m F (G + Polynomial.aeval (X 1) F * H) := by
  change shift m H (s m F G) = _
  rw [map_s, shift_x, shift_y, shift_u, s, middle, middle, map_add, map_mul,
      ← Polynomial.aeval_algHom_apply, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  unfold shiftValue
  ring

theorem shear_v (F : Polynomial k) (G : Plane k) :
    shear m H (v m F G) = v m F (G + Polynomial.aeval (X 1) F * H) := by
  have hx : shear m H (X 0) = X 0 := shift_x m H
  have h := congrArg (shear m H) (polynomialPair m F G)
  rw [map_mul, map_add, map_pow, map_mul, map_pow, ← Polynomial.aeval_algHom_apply,
      hx, shear_s, shear_u] at h
  apply mul_left_cancel₀ (X_ne_zero 0)
  rw [h, polynomialPair]

theorem decompose (G : Plane k) {r : ℕ}
    (h : aeval ![Polynomial.X, (0 : Polynomial k)] G = Polynomial.X^r) :
    ∃ H : Plane k, G = X 0^r + X 1*H := by
  let φ := Polynomial.aeval (R := k) (X (0 : Fin 2) : Plane k)
  have he : aeval ![X 0, (0 : Plane k)] G = X 0^r := by
    have hh := congrArg φ h
    rw [comp_aeval_apply, map_pow] at hh
    have he' : (fun i : Fin 2 => φ (![Polynomial.X,0] i)) = ![X 0, (0 : Plane k)] := by
      funext i
      fin_cases i
      · exact Polynomial.aeval_X _
      · exact map_zero φ
    rwa [he', show φ Polynomial.X = X 0 from Polynomial.aeval_X _] at hh
  have hd : (X 1 : Plane k) ∣ G - X 0^r := by
    rw [← he]
    have hh := dvd_aeval_sub_of_forall_dvd_sub G (a := (X 1 : Plane k))
      (f := X) (g := ![X 0,0]) (by intro i; fin_cases i <;> simp)
    rwa [aeval_X_left_apply] at hh
  obtain ⟨H,hH⟩ := hd
  exact ⟨H, sub_eq_iff_eq_add'.mp hH⟩

end KorasRussell.Relative.Model
