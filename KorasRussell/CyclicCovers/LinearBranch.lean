module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Contact along a polynomial line

Over the residue field of the distinguished locus, the polynomial on the
line must vanish to order at least `p`. When the degree bound is sharp,
the coefficient of this pure power is forced by the first derivative of
the `z` coordinate.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {A : Type*} [CommRing A] [IsDomain A]

omit [IsDomain A] in
theorem branch_order {p q d n : ℕ} (hd : 2 ≤ d)
    (g y z t : A[X]) (ω : A)
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hg : eval ω g = 0) (hz : (X - C ω) ^ n ∣ z ^ p) (ht : (X - C ω) ^ n ∣ t ^ q) :
    (X - C ω) ^ n ∣ g := by
  let L := X - C ω
  let m := 1 + g ^ (d - 1) * y
  have hp : L ∣ g ^ (d - 1) * y :=
    dvd_mul_of_dvd_left (dvd_pow (dvd_iff_isRoot.mpr hg) (by omega)) _
  have hcop : IsCoprime L m := by
    obtain ⟨a, ha⟩ := hp
    exact ⟨-a, 1, by unfold m; rw [ha]; ring⟩
  have hprod : g * m = -(z ^ p + t ^ q) := by
    unfold m
    rw [mul_add, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rwa [add_assoc (g + g ^ d * y), add_eq_zero_iff_eq_neg] at he
  apply hcop.pow_left.dvd_of_dvd_mul_right
  rw [hprod, dvd_neg]
  exact dvd_add hz ht

/-- If the two contact orders are distinct, a nonzero polynomial whose
degree does not exceed the smaller order is forced to be a pure power.
The leading coefficient is determined by the term of smaller order. -/
theorem branch_shape {p q d i j : ℕ} (hpq : i * p < j * q) (hd : 2 ≤ d)
    (g y z t : A[X]) (ω : A)
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hg : eval ω g = 0) (hz : (X - C ω) ^ i ∣ z) (ht : (X - C ω) ^ j ∣ t)
    (hne : g ≠ 0) (hn : g.natDegree ≤ i * p) :
    g = C (-(eval ω (z /ₘ (X - C ω) ^ i) ^ p)) * (X - C ω) ^ (i * p) := by
  let L := X - C ω
  have hL : L ≠ 0 := X_sub_C_ne_zero _
  have hLω : eval ω L = 0 := by simp [L]
  have hz' : L ^ (i * p) ∣ z ^ p := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hz p
  have ht' : L ^ (i * p) ∣ t ^ q := by
    apply (pow_dvd_pow L hpq.le).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ht q
  obtain ⟨b, hb⟩ := branch_order hd g y z t ω he hg hz' ht'
  have hb0 : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hne)
  have hbd : b.natDegree = 0 := by
    rw [hb, natDegree_mul (pow_ne_zero _ hL) hb0, natDegree_pow, natDegree_X_sub_C, mul_one] at hn
    omega
  let a := b.coeff 0
  have hga : g = L ^ (i * p) * C a := hb.trans (congrArg (_ * ·) (eq_C_of_natDegree_eq_zero hbd))
  obtain ⟨v, hv⟩ := hz
  obtain ⟨w, hw⟩ := ht
  let m := 1 + g ^ (d - 1) * y
  have hm : eval ω m = 1 := by
    simp [m, hg, zero_pow (show d - 1 ≠ 0 by omega)]
  have he' : g * m = -(z ^ p + t ^ q) := by
    unfold m
    rw [mul_add, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rwa [add_assoc (g + g ^ d * y), add_eq_zero_iff_eq_neg] at he
  have hr : C a * m = -(v ^ p + L ^ (j * q - i * p) * w ^ q) := by
    apply mul_left_cancel₀ (pow_ne_zero (i * p) hL)
    rw [← mul_assoc, ← hga, he', hv, hw, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_neg,
      mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq.le]
  have ha := congrArg (eval ω) hr
  simp only [eval_mul, eval_C, hm, mul_one, eval_neg, eval_add, eval_pow,
    hLω, zero_pow (show j * q - i * p ≠ 0 by omega), zero_mul, add_zero] at ha
  rw [hv, mul_divByMonic_cancel_left v ((monic_X_sub_C ω).pow i), ← ha, hga, mul_comm]

omit [IsDomain A] in
/-- First-order tangency gives at least a double zero. -/
theorem square_dvd_of_contact (z : A[X]) (ω : A)
    (hz : eval ω z = 0) (hder : eval ω (derivative z) = 0) :
    (X - C ω) ^ 2 ∣ z := by
  obtain ⟨v, hv⟩ := dvd_iff_isRoot.mpr (IsRoot.def.mpr hz)
  have he : eval ω v = 0 := by
    rw [hv, derivative_mul, map_sub, derivative_X, derivative_C, sub_zero, one_mul] at hder
    simpa using hder
  rw [hv, pow_two]
  exact mul_dvd_mul_left _ (dvd_iff_isRoot.mpr he)

/-- The leading and penultimate coefficients recover the location of
the multiple root without taking roots in the residue field. -/
theorem pure_coefficients (p : ℕ) (hp : 0 < p) (a ω : A) :
    (C a * (X - C ω) ^ p).coeff p = a ∧
    (C a * (X - C ω) ^ p).coeff (p - 1) = -(p : A) * a * ω := by
  have hd : ((X - C ω) ^ p).natDegree = p := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hl := ((monic_X_sub_C ω).pow p).leadingCoeff
  rw [leadingCoeff, hd] at hl
  have hn := (monic_X_sub_C ω).nextCoeff_pow p
  rw [nextCoeff_X_sub_C, nextCoeff, hd, ite_eq_right hp.ne', nsmul_eq_mul] at hn
  rw [coeff_C_mul, coeff_C_mul, hl, hn, mul_one]
  exact ⟨rfl, by ring⟩

end KorasRussell.PolynomialCover
