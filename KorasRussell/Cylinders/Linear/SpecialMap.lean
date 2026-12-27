module

public import KorasRussell.Cylinders.Bases.Cone
public import Mathlib.Data.Nat.ModEq

/-!
# The exceptional fibre of a first-kind hypersurface

Use z = λ^q and t = ε λ^p, with ε^q = −1. Reduction in z and comparison
of exponents modulo p identify the kernel of this parametrization.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Linear

abbrev Plane (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k
abbrev Space (k : Type*) [CommRing k] := Polynomial (Plane k)

variable {k : Type*} [Field k] {p q d : ℕ} {ε : k}

/-- Normalization parameters in the order λ, y. -/
def specialMap (p : ℕ) (hd : 0 < d) (hε : ε ^ q = -1) :
    KR k p q d →ₐ[k] Plane k :=
  KR.lift k p q d 0 (X 1) (X 0^q) (C ε * X 0^p) (by
    rw [zero_pow hd.ne', zero_mul, zero_add, zero_add, mul_pow, ← map_pow,
      hε, map_neg, map_one, ← pow_mul, ← pow_mul, Nat.mul_comm q p]
    ring)

private def profile (p q : ℕ) (i : Exponent) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (i 2*q + i 3*p) + Finsupp.single 1 (i 1)

private theorem profile_zero (i : Exponent) :
    profile p q i 0 = i 2*q + i 3*p := by simp [profile]

private theorem profile_one (i : Exponent) : profile p q i 1 = i 1 := by simp [profile]

private theorem profile_inj (hc : Nat.Coprime p q) {i j : Exponent}
    (hi : i 2 < p) (hj : j 2 < p) (hi₀ : i 0 = 0) (hj₀ : j 0 = 0)
    (h : profile p q i = profile p q j) : i = j := by
  have hw := DFunLike.congr_fun h 0
  have hy := DFunLike.congr_fun h 1
  rw [profile_zero, profile_zero] at hw
  rw [profile_one, profile_one] at hy
  have hz : i 2 = j 2 := by
    have hu := congrArg (· % p) hw
    simp only [Nat.add_mul_mod_self_right] at hu
    exact (Nat.ModEq.cancel_right_of_coprime hc hu).eq_of_lt_of_lt hi hj
  rw [hz] at hw
  have ht := Nat.mul_right_cancel ((Nat.zero_le _).trans_lt hi) (Nat.add_left_cancel hw)
  apply Finsupp.ext
  intro l
  fin_cases l
  · exact hi₀.trans hj₀.symm
  · exact hy
  · exact hz
  · exact ht

variable (hd : 0 < d) (hε : ε ^ q = -1)

private theorem monomial_image (i : Exponent) (c : k) :
    specialMap p hd hε (KR.proj k p q d (monomial i c)) =
      if i 0 = 0 then monomial (profile p q i) (c * ε ^ i 3) else 0 := by
  rw [monomial_four, map_mul, map_mul, map_mul, map_mul]
  simp only [map_pow, map_mul, show KR.proj k p q d (C c) = algebraMap k _ c from
    (KR.proj k p q d).commutes c, AlgHom.commutes, algebraMap_eq]
  rw [show specialMap p hd hε (KR.proj k p q d (X 0)) = 0 from KR.lift_x _ _ _ _ _ _ _ _ _,
    show specialMap p hd hε (KR.proj k p q d (X 1)) = X 1 from KR.lift_y _ _ _ _ _ _ _ _ _,
    show specialMap p hd hε (KR.proj k p q d (X 2)) = X 0^q from KR.lift_z _ _ _ _ _ _ _ _ _,
    show specialMap p hd hε (KR.proj k p q d (X 3)) = C ε * X 0^p from KR.lift_t _ _ _ _ _ _ _ _ _]
  split_ifs with h
  · rw [h, pow_zero, one_mul, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, profile_zero, profile_one, map_mul, map_pow, pow_add, mul_pow,
      ← pow_mul, ← pow_mul, Nat.mul_comm p, Nat.mul_comm q]
    ring
  · rw [zero_pow h, zero_mul, zero_mul, zero_mul, mul_zero]

theorem special_kernel (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (a : KR k p q d) : specialMap p hd hε a = 0 ↔ KR.x k p q d ∣ a := by
  constructor
  · obtain ⟨f, hf, rfl⟩ := original_reduced hp a
    intro h
    have hu : X 0 ∣ f := by
      rw [← pow_one (X 0 : Ambient k)]
      apply power_dvd_of_support
      intro i hi
      by_contra! h₀
      have hi₀ : i 0 = 0 := by omega
      have hsum : ∑ j ∈ f.support, specialMap p hd hε (KR.proj k p q d
          (monomial j (f.coeff j))) = 0 := by
        rwa [← map_sum, ← map_sum, support_sum_monomial_coeff]
      have hv := congrArg (fun v : Plane k => v.coeff (profile p q i)) hsum
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem i hi] at hv
      · rw [monomial_image, ite_eq_left hi₀, coeff_monomial, ite_eq_left rfl] at hv
        have hne : ε ≠ 0 := by
          intro hε'
          rw [hε', zero_pow hq.ne'] at hε
          exact neg_ne_zero.mpr one_ne_zero hε.symm
        exact mul_ne_zero (mem_support_iff.mp hi) (pow_ne_zero _ hne) hv
      · intro j hj hji
        rw [monomial_image]
        split_ifs with hj₀
        · rw [coeff_monomial]
          apply ite_eq_right
          intro he
          have hr := (degreeOf_lt_iff hp).mp hf
          exact hji (profile_inj hc (hr j hj) (hr i hi) hj₀ hi₀ he.symm)
        · rfl
    exact map_dvd _ hu
  · rintro ⟨a, rfl⟩
    rw [map_mul, show specialMap p hd hε (KR.x k p q d) = 0 from
      KR.lift_x _ _ _ _ _ _ _ _ _, zero_mul]

end KorasRussell.Cylinders.Linear
