module

public import Torus.Shear
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The binomial version of the shear lemma

The inverse square root can also be taken literally as the printed
binomial polynomial. Vandermonde's convolution is used in the nilpotent
quotient, with no analytic convergence assumptions.
-/

@[expose] public section
noncomputable section
namespace Torus.Jet
open MvPolynomial Finset

def binom (k : ℕ) (s : ℂ) : P :=
  ∑ i ∈ range (k+1), C (Ring.choose s i) * (r*b)^i

theorem binom_base (k : ℕ) (s : ℂ) : r ∣ binom k s - 1 := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,sum_range_succ,add_sub_right_comm]
    exact dvd_add ih (dvd_mul_of_dvd_right
      ((dvd_mul_right r b).trans (dvd_pow_self _ (Nat.succ_ne_zero k))) _)

theorem binom_zero (k : ℕ) : binom k 0 = 1 := by
  induction k with
  | zero => simp [binom]
  | succ k ih =>
    rw [binom,sum_range_succ,Ring.choose_zero_succ,map_zero,zero_mul,add_zero]
    exact ih

theorem binom_one {k : ℕ} (hk : 0 < k) : binom k 1 = 1+r*b := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k; simp [binom,sum_range_succ]
    have he : Ring.choose (1:ℂ) (k+1) = 0 := by
      simpa [Nat.choose_eq_zero_of_lt (by omega : 1 < k+1)] using
        Ring.choose_natCast (R := ℂ) 1 (k+1)
    rw [binom,sum_range_succ,he,map_zero,zero_mul,add_zero]
    exact ih (by omega)

theorem binom_mul {R : Type*} [CommRing R] (f : P →+* R) {k : ℕ}
    (hf : f r ^ (k+1) = 0) (s t : ℂ) :
    f (binom k (s+t)) = f (binom k s) * f (binom k t) := by
  let T := range (k+1)
  let S := (T ×ˢ T).filter fun ij => ij.1 + ij.2 ∈ T
  let F (ij : ℕ × ℕ) :=
    f (C (Ring.choose s ij.1) * (r*b)^ij.1) * f (C (Ring.choose t ij.2) * (r*b)^ij.2)
  have he (ij : ℕ × ℕ) (h : ij ∈ S) : ij.1 + ij.2 ∈ T := (mem_filter.mp h).2
  have H (i : ℕ) (hi : i ∈ T) : (S.filter fun ij => ij.1+ij.2 = i) = antidiagonal i := by
    ext ⟨a,b⟩
    simp only [S,T,mem_filter,mem_product,mem_range,mem_antidiagonal] at *
    omega
  unfold binom
  rw [map_sum,map_sum,map_sum]
  calc
    _ = ∑ ij ∈ S, F ij := by
      rw [← sum_fiberwise_of_maps_to he F]
      apply sum_congr rfl
      intro i hi
      rw [H i hi,Ring.add_choose_eq _ (Commute.all _ _),map_sum,sum_mul,map_sum]
      apply sum_congr rfl
      intro ij hij
      have hh := mem_antidiagonal.mp hij
      unfold F
      rw [map_mul C,← hh,pow_add,mul_mul_mul_comm,map_mul f]
    _ = ∑ ij ∈ T ×ˢ T, F ij := by
      apply sum_subset (filter_subset _ _)
      intro ij hij hn
      have h : k+1 ≤ ij.1+ij.2 := le_of_not_gt fun h =>
        hn (mem_filter.mpr ⟨hij,mem_range.mpr h⟩)
      have hz : (f r * f b)^(ij.1+ij.2) = 0 := by
        rw [mul_pow,pow_eq_zero_of_le h hf,zero_mul]
      unfold F
      simp only [map_mul,map_pow]
      rw [mul_mul_mul_comm,← pow_add,hz,mul_zero]
    _ = _ := by rw [sum_product,sum_mul]; simp only [F,mul_sum,T]

theorem binom_error {k : ℕ} (hk : 0 < k) :
    r^(k+1) ∣ (1+r*b)*(binom k (-1/2))^2-1 := by
  let f := Ideal.Quotient.mk (Ideal.span {r^(k+1)})
  have hf : f r ^ (k+1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  change f _ = f _
  rw [← binom_one hk,map_mul,map_pow,sq,← binom_mul f hf,← binom_mul f hf,
    show (1:ℂ) + (-1/2 + -1/2) = 0 by norm_num,binom_zero]

/-- Lemma 1 with the exact first k+1 terms and both error polynomials. -/
theorem binomial_chart {k : ℕ} (hk : 0 < k) :
    ∃ c : Chart k, r^(k+1) ∣ c.φ a - a*binom k (-1/2) := by
  obtain ⟨φ,hφ,h⟩ := approximate k (a*binom k (-1/2)) (by
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right (binom_base _ _) _)
  have hd := dvd_sub_comm.mp h
  have he : r^(k+1) ∣ (1+r*b)*(φ a)^2 - a^2 := by
    convert dvd_add (dvd_mul_of_dvd_left (binom_error hk) (a^2))
      (dvd_mul_of_dvd_right (hd.trans (sub_dvd_pow_sub_pow _ _ 2)) (1+r*b)) using 1
    ring
  obtain ⟨H,hH⟩ := he
  obtain ⟨Q,hQ⟩ := hφ.second
  exact ⟨⟨φ,hφ,H,Q,by rw [← hH]; ring,by rw [← hQ]; ring⟩,hd⟩

end Torus.Jet
