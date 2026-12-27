module

public import KorasRussell.CyclicCovers.Splitting.Binomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! # The divisibility of the projection degree at sharp contact -/

@[expose] public section

open Polynomial
open scoped IntermediateField
open KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.PolynomialCover.Projection

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F]

/-- Without a proper power already in the ground field, a root of a
binomial forces the whole degree to divide the extension degree. -/
theorem exponent_dvd_finrank {E : Type*} [Field E] [Algebra F E]
    (κ : K →+* F) {p : ℕ} (hp : 0 < p) {a : F} (ha : a ≠ 0)
    (h : ∀ j : ℕ, 2 ≤ j → j ∣ p → ∀ c : F, c ^ j ≠ a)
    {ξ : E} (he : ξ ^ p = algebraMap F E a) : p ∣ Module.finrank F E := by
  have hz : aeval ξ (X ^ p - C a) = 0 := by
    rw [aeval_sub, _root_.map_pow, aeval_X, aeval_C, he, sub_self]
  have hi : IsIntegral F ξ := ⟨_, monic_X_pow_sub_C _ hp.ne', hz⟩
  let M := minpoly F ξ
  let j : factors (X ^ p - C a) :=
    ⟨M, minpoly.monic hi, minpoly.irreducible hi, minpoly.dvd F ξ hz⟩
  obtain ⟨hd, ⟨c,hc⟩, _⟩ := factor_exponent κ hp ha j
  have hdiv := Nat.div_dvd_of_dvd hd
  have hpos := Nat.pos_of_dvd_of_pos hdiv hp
  have hlt : ¬2 ≤ p / j.val.natDegree := fun hle ↦ h _ hle hdiv _ hc
  have hh := Nat.div_mul_cancel hd
  rw [show p / j.val.natDegree = 1 by omega, one_mul] at hh
  have hfin : Module.finrank F F⟮ξ⟯ = p := (IntermediateField.adjoin.finrank hi).trans hh
  rw [← Module.finrank_mul_finrank F F⟮ξ⟯ E, hfin]
  exact dvd_mul_right _ _

omit [IsAlgClosed K] in
theorem branch_divides {p q d m : ℕ} (hd : 2 ≤ d) (g y z t h : F[X])
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hx : h ∣ g) (hz : h ^ m ∣ z ^ p) (ht : h ^ m ∣ t ^ q) :
    h ^ m ∣ g := by
  have hh : h ∣ g ^ (d - 1) * y :=
    dvd_mul_of_dvd_left (dvd_pow hx (by omega)) _
  have hcop : IsCoprime h (1 + g ^ (d - 1) * y) := by
    obtain ⟨r, hr⟩ := hh
    exact ⟨-r, 1, by rw [hr]; ring⟩
  apply hcop.pow_left.dvd_of_dvd_mul_right
  rw [mul_add, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [add_assoc (g + g ^ d * y), add_eq_zero_iff_eq_neg] at he
  rw [he, dvd_neg]
  exact dvd_add hz ht

/-- In the absence of proper powers, the coefficient of a pure contact
term forces a divisibility of the projected field degree. -/
theorem degree_divisibility (κ : K →+* F) {p q d i j : ℕ} (hp : 0 < p) (hd : 2 ≤ d)
    (hpq : i * p < j * q) (g y z t h : F[X]) (hh : Irreducible h)
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hx : h ∣ g) (hz : h ^ i ∣ z) (ht : h ^ j ∣ t) (hn : g ≠ 0)
    (hpow : ∀ m : ℕ, 2 ≤ m → ∀ H : F[X], H ^ m ≠ g)
    (hle : g.natDegree ≤ i * p * h.natDegree) : p ∣ h.natDegree := by
  have hz' : h ^ (i*p) ∣ z ^ p := by rw [pow_mul]; exact pow_dvd_pow_of_dvd hz _
  have ht' : h ^ (i*p) ∣ t ^ q := by
    apply (pow_dvd_pow h hpq.le).trans
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd ht _
  obtain ⟨b,hb⟩ := branch_divides hd g y z t h he hx hz' ht'
  have hb0 := right_ne_zero_of_mul (show h ^ (i*p) * b ≠ 0 by rwa [← hb])
  have hbdeg : b.natDegree = 0 := by
    rw [hb, natDegree_mul (pow_ne_zero _ hh.ne_zero) hb0, natDegree_pow] at hle
    omega
  let a := b.coeff 0
  have hba : b = C a := eq_C_of_natDegree_eq_zero hbdeg
  have ha : a ≠ 0 := C_ne_zero.mp (hba ▸ hb0)
  rw [hba] at hb
  have hnp (m : ℕ) (hm : 2 ≤ m) (hm' : m ∣ p) (c : F) (hc : c ^ m = a) : False := by
    obtain ⟨r,hr⟩ := hm'
    apply hpow m hm (h ^ (i * r) * C c)
    rw [mul_pow, ← _root_.map_pow, hc, ← pow_mul, hb, hr, mul_assoc i, Nat.mul_comm r m]
  obtain ⟨v,hv⟩ := hz
  obtain ⟨w,hw⟩ := ht
  have hprod : g * (1 + g ^ (d - 1) * y) = -(z ^ p + t ^ q) := by
    rw [mul_add, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rwa [add_assoc (g + g ^ d * y), add_eq_zero_iff_eq_neg] at he
  have hred : C a * (1 + g ^ (d - 1) * y) =
      -(v ^ p + h ^ (j*q - i*p) * w ^ q) := by
    apply mul_left_cancel₀ (pow_ne_zero (i*p) hh.ne_zero)
    rw [← mul_assoc, ← hb, hprod, hv, hw, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_neg,
      mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq.le]
  have : Fact (Irreducible h) := ⟨hh⟩
  let π := AdjoinRoot.mk h
  have hg0 : π g = 0 := AdjoinRoot.mk_eq_zero.mpr hx
  have hu := congrArg π hred
  simp only [_root_.map_mul, _root_.map_pow, _root_.map_add, _root_.map_neg, map_one,
    hg0, show π h = 0 from AdjoinRoot.mk_self, zero_pow (show d - 1 ≠ 0 by omega),
    zero_pow (show j*q - i*p ≠ 0 by omega), zero_mul, add_zero, mul_one] at hu
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) hp
  let η := algebraMap F (AdjoinRoot h)
  have heq : (η (κ ε) * π v) ^ p = η a := by
    rw [mul_pow, ← _root_.map_pow, ← _root_.map_pow κ, hε, _root_.map_neg,
      map_one, _root_.map_neg, map_one, neg_one_mul]
    exact hu.symm
  have hdiv := exponent_dvd_finrank κ hp ha hnp heq
  rwa [(AdjoinRoot.powerBasis hh.ne_zero).finrank, AdjoinRoot.powerBasis_dim hh.ne_zero] at hdiv

end KorasRussell.PolynomialCover.Projection
