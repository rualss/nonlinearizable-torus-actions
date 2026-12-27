module

public import KorasRussell.RelativeCancellation.Homogeneous.Divisors

/-!
# An integral congruence on the second base

Every derivative along the added variables in the second decomposition
kills u and v. The two equations force the derivative of S to be divisible
by uv. Thus S differs from an element of the second base by a multiple of uv.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {k B : Type*} [Field k] [CharZero k] [CommRing B]
  [UniqueFactorizationMonoid B] [Algebra k B]

theorem derivative_dvd {x y u s v : B} {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hu : IsRelPrime u x) (hs : s = x^r + u*y) (hv : x*v = s^m + u*u^m)
    (D : Derivation k B B) (hDu : D u = 0) (hDv : D v = 0) : u*v ∣ D s := by
  obtain ⟨hus, huv, hsv⟩ := marks_relPrime (by omega) hu hs hv
  have hx : v * D x = m * s^(m-1) * D s := by
    have hh := congrArg D hv
    simp only [map_add, D.leibniz, D.leibniz_pow, hDu, hDv, smul_eq_mul, nsmul_eq_mul,
      mul_zero, zero_add, add_zero] at hh
    rwa [mul_assoc]
  have h₀ : D s = r * x^(r-1) * D x + u * D y := by
    have hh := congrArg D hs
    simpa only [map_add, D.leibniz, D.leibniz_pow, hDu, smul_eq_mul, nsmul_eq_mul,
      mul_zero, add_zero, mul_assoc] using hh
  have h₁ : IsUnit (m : B) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega) : (m : k) ≠ 0)).map (algebraMap k B)
  have h₂ : IsUnit (1 - (m : B)*r) := by
    have hne : (m : k)*r ≠ 1 := by
      rw [← Nat.cast_mul]
      exact_mod_cast (show m*r ≠ 1 by nlinarith)
    simpa only [map_sub, map_mul, map_one, map_natCast] using
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne.symm)).map (algebraMap k B)
  apply huv.mul_dvd
  · have hh : x*v * D s = r * x^r * (v * D x) + x*v*u * D y := by
      rw [h₀]
      have he : x*x^(r-1) = x^r := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      linear_combination (r : B) * v * D x * he
    rw [hx, hv] at hh
    apply (h₂.isRelPrime_right.mul_right (hus.pow_right (n := m))).dvd_of_dvd_mul_left
    refine ⟨(s^m + u*u^m) * D y - u^m * D s - m*r*y*s^(m-1)*D s, ?_⟩
    have he : s*s^(m-1) = s^m := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
    linear_combination hh - (m : B)*r*s^(m-1)*D s*hs + (m : B)*r*D s*he
  · exact (h₁.isRelPrime_right.mul_right hsv.symm.pow_right).dvd_of_dvd_mul_left ⟨_, hx.symm⟩

omit [CharZero k] [UniqueFactorizationMonoid B] in
def transport {A : Type*} [CommRing A] [Algebra k A] (e : B ≃ₐ[k] A)
    (D : Derivation k A A) : Derivation k B B where
  toLinearMap := e.symm.toLinearMap.comp (D.toLinearMap.comp e.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

omit [CharZero k] [UniqueFactorizationMonoid B] in
theorem transport_apply {A : Type*} [CommRing A] [Algebra k A] (e : B ≃ₐ[k] A)
    (D : Derivation k A A) (x : B) : transport e D x = e.symm (D (e x)) := rfl

variable {A : Type*} [CommRing A] [Algebra k A] {n m r : ℕ}

theorem first_congruence (hm : 2 ≤ m) (hr : 2 ≤ r)
    (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) {a b : A}
    (ha : e (U k n m) = C a) (hb : e (V k n m r) = C b) :
    ∃ c : A, speed k n m r ∣ e.symm (C c) - S k n m r := by
  let : Algebra ℚ A := ((algebraMap k A).comp (algebraMap ℚ k)).toAlgebra
  let p := e (S k n m r)
  have hd (i : Fin n) : C (a*b) ∣ pderiv i p := by
    let D : Derivation k (MvPolynomial (Fin n) A) (MvPolynomial (Fin n) A) :=
      (pderiv i).restrictScalars k
    have hu : transport e D (U k n m) = 0 := by
      rw [transport_apply, ha, show D (C a) = 0 from derivation_C _ _, map_zero]
    have hv : transport e D (V k n m r) = 0 := by
      rw [transport_apply, hb, show D (C b) = 0 from derivation_C _ _, map_zero]
    have h := derivative_dvd hm hr (U_relPrime_x k n m) (y := y k n) (s := S k n m r)
      rfl (relation k n m r (by omega)) (transport e D) hu hv
    have he := map_dvd e h
    rw [map_mul, ha, hb, transport_apply, AlgEquiv.apply_symm_apply, ← map_mul] at he
    exact he
  have hc : C (a*b) ∣ p - C (p.coeff 0) := by
    apply scalar_dvd (by simp)
    intro i
    rw [map_sub, pderiv_C, sub_zero]
    exact hd i
  have h := map_dvd e.symm (dvd_neg.mpr hc)
  rw [neg_sub, map_sub, map_mul, ← ha, ← hb, map_mul e.symm, AlgEquiv.symm_apply_apply,
    AlgEquiv.symm_apply_apply, show p = e _ from rfl, AlgEquiv.symm_apply_apply] at h
  exact ⟨_,h⟩

end KorasRussell.Relative.Homogeneous
