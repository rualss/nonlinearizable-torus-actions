module

public import KorasRussell.RelativeCancellation.Homogeneous.Coordinates
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Transverse polynomial paths

We lift any point on either divisor outside the other one. All divisions
take place in an ordinary polynomial algebra. The first derivative at zero
fixes the desired point even when the displayed denominator is the path
parameter.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

variable {K : Type*} [Field K] [CharZero K] {m r : ℕ}

omit [CharZero K] in
theorem recover_z (hr : 0 < r) {x y u v : K[X]} (hc : IsRelPrime x u)
    (hx : x ≠ 0) (h : x*v = mid r x y u ^ m + u*u^m) :
    ∃ z, Model.first m x y z = u ∧ last m r x y z u = v := by
  have hd : x ∣ u^m * (u+y^m) := by
    refine ⟨v - last m r x y 0 u, ?_⟩
    rw [mul_sub, h, identity m r hr, Model.first]
    ring
  obtain ⟨z, hz⟩ := hc.pow_right.dvd_of_dvd_mul_left hd
  have hu : Model.first m x y z = u := by rw [Model.first, ← hz, add_sub_cancel_right]
  refine ⟨z,hu,mul_left_cancel₀ hx ?_⟩
  rw [identity m r hr, hu, h]

omit [CharZero K] in
private theorem ordinary_slope (hm : 0 < m) (hr : 0 < r) {x v a b : K}
    (hx : x ≠ 0) (hv : v ≠ 0) (h : x*v = (x^r)^m)
    (he : a*v = m * (x^r)^(m-1) * b) :
    r * x^(r-1) * a = (m : K)*r*b := by
  apply mul_right_cancel₀ (mul_ne_zero hx hv)
  have he₁ : x*x^(r-1) = x^r := by rw [← pow_succ', Nat.sub_add_cancel hr]
  have he₂ : x^r*(x^r)^(m-1) = x*v := by rw [← pow_succ', Nat.sub_add_cancel hm, h]
  calc
    _ = r * (x*x^(r-1)) * (a*v) := by ring
    _ = (m : K)*r*b * (x^r*(x^r)^(m-1)) := by rw [he₁,he]; ring
    _ = _ := by rw [he₂]

theorem pathU (hm : 2 ≤ m) (hr : 2 ≤ r) {x y z v : K}
    (hx : x ≠ 0) (hv : v ≠ 0) (hu : x*z = y^m) (he : x*v = (x^r)^m) :
    ∃ a b c : K[X], eval 0 a = x ∧ eval 0 b = y ∧ eval 0 c = z ∧
      Model.first m a b c = X ∧ last m r a b c X = C v := by
  have hmr : 1 - (m : K)*r ≠ 0 := by
    rw [sub_ne_zero, ← Nat.cast_mul]
    exact_mod_cast (show 1 ≠ m*r by nlinarith)
  let d := y / (1 - (m : K)*r)
  let s := C (x^r) + X*C d
  have hs : eval 0 s = x^r := by simp [s]
  have hs' : eval 0 (derivative s) = d := by simp only [s, derivative_add, derivative_C, derivative_mul, derivative_X, one_mul, mul_zero, add_zero, zero_add, eval_C]
  let a := (s^m + X*X^m) * C v⁻¹
  have ha : a*C v = s^m + X*X^m := by
    unfold a
    rw [mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, mul_one]
  have h₀ : eval 0 a = x := by
    have hh := congrArg (eval 0) ha
    rw [eval_mul, eval_C, eval_add, eval_pow, eval_mul (p := X), eval_X, zero_mul,
      add_zero, hs, ← he] at hh
    exact mul_right_cancel₀ hv hh
  have h₁ : eval 0 (derivative a)*v = m * (x^r)^(m-1) * d := by
    have hh := congrArg (fun p : K[X] => eval 0 (derivative p)) ha
    simpa only [derivative_add, derivative_mul, derivative_X, derivative_C, derivative_pow,
      eval_add, eval_mul, eval_X, eval_one, eval_zero, eval_C, eval_pow, hs, hs',
      zero_mul, mul_zero, one_mul, add_zero, zero_pow (show m ≠ 0 by omega)] using hh
  have hd : X ∣ s-a^r := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_sub, eval_pow, hs, h₀, sub_self]
  obtain ⟨b, hb⟩ := hd
  have hb₀ : eval 0 b = y := by
    have hh := congrArg (fun p : K[X] => eval 0 (derivative p)) hb
    simp only [derivative_sub, derivative_pow, derivative_mul, derivative_X, eval_sub,
      eval_C, eval_pow, eval_mul, eval_add, eval_X, zero_mul, one_mul,
      add_zero, hs', h₀] at hh
    rw [ordinary_slope (by omega) (by omega) hx hv he h₁] at hh
    rw [← hh, ← one_sub_mul, show d = _ from rfl, mul_div_cancel₀ _ hmr]
  have hca : IsRelPrime a X := by
    apply IsRelPrime.symm
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    rwa [X_dvd_iff, coeff_zero_eq_eval_zero, h₀]
  have hne : a ≠ 0 := fun h => hx (by rw [← h₀,h,eval_zero])
  have ht : mid r a b X = s := by rw [mid, ← hb, add_sub_cancel]
  obtain ⟨c,hc,hv'⟩ := recover_z (m := m) (r := r) (by omega) hca hne
    (v := C v) (by rw [ht, ha])
  have hc₀ : eval 0 c = z := by
    have hh := congrArg (eval 0) hc
    rw [Model.first, eval_sub, eval_mul, eval_pow, eval_X, h₀, hb₀, sub_eq_zero, ← hu] at hh
    exact mul_left_cancel₀ hx hh
  exact ⟨a,b,c,h₀,hb₀,hc₀,hc,hv'⟩

theorem pathV (hm : 2 ≤ m) (hr : 2 ≤ r) {x y z u : K}
    (hu : u ≠ 0) (h₀ : mid r x y u ^ m + u*u^m = 0)
    (hv : last m r x y z u = 0) :
    ∃ a b c : K[X], eval 0 a = x ∧ eval 0 b = y ∧ eval 0 c = z ∧
      Model.first m a b c = C u ∧ last m r a b c (C u) = X := by
  let t := mid r x y u
  have ht : t ≠ 0 := by
    intro ht
    change t^m + u*u^m = 0 at h₀
    rw [ht, zero_pow (show m ≠ 0 by omega), zero_add] at h₀
    exact mul_ne_zero hu (pow_ne_zero _ hu) h₀
  let d := x / (m * t^(m-1))
  have hd : m * t^(m-1) * d = x :=
    mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (pow_ne_zero _ ht))
  let s := C t + X*C d
  have hs : eval 0 s = t := by simp [s]
  have hs' : eval 0 (derivative s) = d := by simp [s, derivative_mul]
  have hdiv : X ∣ s^m + C (u*u^m) := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, eval_add, eval_pow, hs, eval_C]
    exact h₀
  obtain ⟨a, ha⟩ := hdiv
  have ha₀ : eval 0 a = x := by
    have hh := congrArg (fun p : K[X] => eval 0 (derivative p)) ha
    simp only [derivative_add, derivative_pow, derivative_C, derivative_mul, derivative_X,
      add_zero, one_mul, eval_mul, eval_C, eval_pow, eval_add, eval_X, zero_mul,
      hs, hs', hd] at hh
    exact hh.symm
  have hu' : IsUnit (C u) := (isUnit_iff_ne_zero.mpr hu).map C
  obtain ⟨b,hb⟩ := (hu'.dvd : C u ∣ s - a^r)
  have ht' : mid r a b (C u) = s := by rw [mid, ← hb, add_sub_cancel]
  have hb₀ : eval 0 b = y := by
    have hh := congrArg (eval 0) hb
    rw [eval_sub, hs, eval_pow, ha₀, eval_mul, eval_C] at hh
    apply mul_left_cancel₀ hu
    rw [← hh]
    exact add_sub_cancel_left _ _
  let M := a^(r-1) * Model.difference m (mid r a b (C u)) (C u*b)
  obtain ⟨c,hc⟩ := ((hu'.pow m).dvd : C u ^ m ∣ X-M)
  have hv' : last m r a b c (C u) = X := by
    change C u ^ m * c + M = X
    rw [← hc, sub_add_cancel]
  have hc₀ : eval 0 c = z := by
    have hh := congrArg (evalRingHom 0) hv'
    rw [map_last, coe_evalRingHom, ha₀, hb₀, eval_C, eval_X] at hh
    apply mul_left_cancel₀ (pow_ne_zero m hu)
    exact add_right_cancel (hh.trans hv.symm)
  have h₁ : Model.first m a b c = C u := by
    have hh := identity m r (by omega) a b c (C u)
    rw [hv', ht', mul_comm a, ← ha, map_mul, map_pow, add_right_inj] at hh
    exact (hu'.pow m).mul_right_cancel hh.symm
  exact ⟨a,b,c,ha₀,hb₀,hc₀,h₁,hv'⟩

end KorasRussell.Relative.Homogeneous
