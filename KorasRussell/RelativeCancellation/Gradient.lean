module

public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Module.Torsion.Field
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Gradients over rational algebras

A scalar dividing all partial derivatives divides the polynomial after
subtraction of the constant coefficient. A nonzero partial derivative has
strictly smaller total degree. We also record the two-variable chain rule.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

variable {R : Type*} [CommRing R] {σ : Type*}

theorem derivative_smaller {p : MvPolynomial σ R} {i : σ} (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have hp : 0 < p.totalDegree := by
    by_contra! h'
    have h₀ := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h')
    exact h (by rw [h₀, pderiv_C])
  rw [totalDegree, Finset.sup_lt_iff hp]
  intro d hd
  rw [mem_support_iff, coeff_pderiv] at hd
  have he : Finsupp.degree (d + Finsupp.single i 1) ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  rw [map_add, Finsupp.degree_single] at he
  exact he

theorem chain (x y : MvPolynomial σ R) (i : σ) (p : MvPolynomial (Fin 2) R) :
    pderiv i (aeval ![x,y] p) =
      aeval ![x,y] (pderiv 0 p) * pderiv i x + aeval ![x,y] (pderiv 1 p) * pderiv i y := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    fin_cases j <;> simp [hp] <;> ring

variable [Algebra ℚ R]

theorem nat_succ_unit (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) :
    IsUnit ((n : R) + 1) := by
  have h : IsUnit ((n+1 : ℕ) : ℚ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  simpa only [map_natCast, map_add, map_one, Nat.cast_succ] using h.map (algebraMap ℚ R)

theorem scalar_dvd {p : MvPolynomial σ R} {r : R} (h0 : p.coeff 0 = 0)
    (h : ∀ i, C r ∣ pderiv i p) : C r ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  intro d
  by_cases hd : d = 0
  · rw [hd, h0]
    exact dvd_zero _
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
  let m := d - Finsupp.single i 1
  have hm : m + Finsupp.single i 1 = d :=
    Finsupp.sub_add_single_one_cancel (Finsupp.mem_support_iff.mp hi)
  have he := (C_dvd_iff_dvd_coeff _ _).mp (h i) m
  rw [coeff_pderiv, hm] at he
  exact (nat_succ_unit R (m i)).dvd_mul_right.mp he

theorem constant_of_partials {p : MvPolynomial σ R} (h : ∀ i, pderiv i p = 0) :
    p = C (p.coeff 0) := by
  have hd : (C (0 : R)) ∣ p - C (p.coeff 0) := by
    refine scalar_dvd ?_ (fun i => ?_)
    · simp
    rw [map_sub, h, pderiv_C, sub_zero]
    exact dvd_zero _
  rw [map_zero, zero_dvd_iff, sub_eq_zero] at hd
  exact hd

theorem has_partial {p : MvPolynomial σ R} (hp : 0 < p.totalDegree) :
    ∃ i, pderiv i p ≠ 0 := by
  by_contra! h
  exact hp.ne' (totalDegree_eq_zero_iff_eq_C.mpr (constant_of_partials h))

variable [IsDomain R]

theorem nonconstant_injective {p : MvPolynomial σ R} (hp : 0 < p.totalDegree) :
    Function.Injective (Polynomial.aeval (R := R) p) := by
  obtain ⟨i, hi⟩ := has_partial hp
  have : HasUniqueDiv R := HasUniqueDiv.of_isTorsionFree ℚ R
  rw [injective_iff_map_eq_zero]
  intro f hf
  induction f using WellFounded.induction (measure (fun f : Polynomial R => f.natDegree)).wf with
  | h f ih =>
    have hd : Polynomial.derivative f = 0 := by
      by_cases h : f.natDegree = 0
      · exact Polynomial.derivative_of_natDegree_zero h
      apply ih _ (Polynomial.natDegree_derivative_lt h)
      have hh := (pderiv i).map_aeval f p
      rw [hf, map_zero, smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_right hi
    rw [Polynomial.eq_C_of_derivative_eq_zero hd, Polynomial.aeval_C,
      ← C_eq_algebraMap] at hf
    have hc := (map_eq_zero_iff _ (C_injective σ R)).mp hf
    rw [Polynomial.eq_C_of_derivative_eq_zero hd, hc, map_zero]

end KorasRussell.Relative
