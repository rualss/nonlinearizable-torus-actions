module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.LinearCombination

/-!
The two dilations, on genuine polynomials and finite representatives.
Finite order N+2c+1 suffices to check a normalized row in the second step.
-/
@[expose] public section

namespace ComplexityTwo.Dilation
noncomputable section
open MvPolynomial Finset

variable {A σ ι : Type*} [CommRing A]

abbrev i (x : A) := algebraMap A (Localization.Away x)

def scale (x : A) (n : ℕ) : MvPolynomial σ (Localization.Away x) →+*
    MvPolynomial σ (Localization.Away x) :=
  eval₂Hom C (fun j => C (i x x ^ n) * X j)

/-- Every nonconstant part becomes x times an integral polynomial.
The constant coefficient is allowed to be meromorphic. -/
theorem first (x : A) (p : MvPolynomial σ (Localization.Away x)) :
    ∃ d : ℕ, ∀ n ≥ d, ∃ q : MvPolynomial σ A,
      scale x n p = C (eval 0 p) + C (i x x) * map (i x) q := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,fun _ _ => ⟨0,by simp [scale]⟩⟩
  | add p q hp hq =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,he⟩ := hq
    refine ⟨max d e, fun n hn => ?_⟩
    obtain ⟨a,ha⟩ := hd n (le_trans (le_max_left _ _) hn)
    obtain ⟨b,hb⟩ := he n (le_trans (le_max_right _ _) hn)
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,map_add,map_add]; ring⟩
  | mul_X p j hp =>
    obtain ⟨d,hd⟩ := hp
    obtain ⟨e,c,hc⟩ := IsLocalization.Away.surj x (eval 0 p)
    refine ⟨max d (e+1), fun n hn => ?_⟩
    obtain ⟨q,hq⟩ := hd n (le_trans (le_max_left _ _) hn)
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_right _ _) hn)
    have ht : eval 0 p * i x x ^ n = i x x * i x (c*x^k) := by
      change eval 0 p * i x x ^ e = i x c at hc
      rw [hk,pow_add,pow_succ,map_mul,map_pow,← hc]
      ring
    refine ⟨(C (c*x^k) + q*C (x^n))*X j, ?_⟩
    have hs : scale x n (X j : MvPolynomial σ (Localization.Away x)) =
        C (i x x ^ n) * X j := eval₂Hom_X' _ _ _
    have htc := congrArg (C : _ →+* MvPolynomial σ (Localization.Away x)) ht
    rw [map_mul,map_mul] at htc
    rw [map_mul,hq,hs,map_mul,eval_X,Pi.zero_apply,mul_zero,map_zero,zero_add,
      map_mul,map_add,map_C,map_mul (map (i x)),map_C,map_pow (i x) x n,map_X]
    linear_combination X j * htc

theorem finite_first [Finite ι] (x : A) (p : ι → MvPolynomial σ (Localization.Away x))
    (h : ∀ j, ∃ a, eval 0 (p j) = i x a) :
    ∃ d : ℕ, ∀ n ≥ d, ∀ j, ∃ (a : A) (q : MvPolynomial σ A),
      eval 0 (p j) = i x a ∧ scale x n (p j) = map (i x) (C a + C x * q) := by
  choose d hd using (fun j => first x (p j))
  obtain ⟨D,hD⟩ := (Set.finite_range d).bddAbove
  refine ⟨D,fun n hn j => ?_⟩
  obtain ⟨a,ha⟩ := h j
  obtain ⟨q,hq⟩ := hd j n (le_trans (hD (Set.mem_range_self _)) hn)
  exact ⟨a,q,ha,by rw [hq,ha,map_add,map_C,map_mul,map_C]⟩

variable [Fintype σ]

def linear (u : σ → A) (p : MvPolynomial σ A) := ∑ j, u j * eval 0 (pderiv j p)

theorem linear_mul_X (u : σ → A) (p : MvPolynomial σ A) (j : σ) :
    linear u (p * X j) = u j * eval 0 p := by
  classical
  rw [linear,sum_eq_single j]
  · simp [pderiv_X]
  · intro l _ hl
    simp [pderiv_X_of_ne (Ne.symm hl)]
  · simp

/-- Taylor's first-order formula over an arbitrary commutative ring. -/
theorem taylor (s : A) (u : σ → A) (p : MvPolynomial σ A) :
    s^2 ∣ eval (s • u) p - eval 0 p - s * linear u p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [linear]
  | add p q hp hq =>
    have he : linear u (p+q) = linear u p + linear u q := by
      simp only [linear,map_add,mul_add,sum_add_distrib]
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,?_⟩
    rw [map_add,map_add,he]
    linear_combination ha + hb
  | mul_X p j hp =>
    obtain ⟨a,ha⟩ := hp
    rw [map_mul,map_mul,eval_X,eval_X,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,linear_mul_X]
    exact ⟨u j*(linear u p+s*a), by linear_combination s*u j*ha⟩

/-- Second dilation in §12 at finite precision, for one arbitrary row. P_j represents
x^c F_j, k_j represents x^c v_j, and D the integral linear output vJ·u.
The conditions are stable under replacement of P by another representative
with the same constant and linear terms to the indicated precision. -/
theorem normalized_row [Fintype ι] (x : A) (n c : ℕ) (hn : 2*c < n)
    (u : σ → A) (P : ι → MvPolynomial σ A) (k a : ι → A) (D : A)
    (ha : ∀ j, x^(n+2*c+1) ∣ eval 0 (P j) - a j)
    (hD : x^(2*c+1) ∣ (∑ j, k j * linear u (P j)) - x^(2*c)*D) :
    x^(n+2*c+1) ∣ (∑ j, k j * (eval (x^n • u) (P j) - a j)) - x^(n+2*c)*D := by
  have ht (j) : x^(n+2*c+1) ∣
      (eval (x^n • u) (P j)-a j) - x^n * linear u (P j) := by
    have h₂ : x^(n+2*c+1) ∣ (x^n)^2 := by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)
    have h₃ := dvd_trans h₂ (taylor (x^n) u (P j))
    have h₄ := dvd_add h₃ (ha j)
    convert h₄ using 1
    ring
  have hsum : x^(n+2*c+1) ∣
      ∑ j, (k j * (eval (x^n • u) (P j)-a j) - x^n*(k j * linear u (P j))) := by
    apply Finset.dvd_sum
    intro j _
    rw [mul_left_comm (x^n),← mul_sub]
    exact (ht j).mul_left _
  rw [sum_sub_distrib,← mul_sum] at hsum
  have hd := mul_dvd_mul_left (x^n) hD
  rw [← pow_add,← Nat.add_assoc,mul_sub,← mul_assoc,← pow_add] at hd
  have hh := dvd_add hsum hd
  rwa [sub_add_sub_cancel] at hh

end
end ComplexityTwo.Dilation
