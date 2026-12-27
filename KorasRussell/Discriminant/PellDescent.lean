module

public import KorasRussell.Discriminant.DoubleCover

/-!
# Degree descent for quadratic norms

Write a quadratic element as `M + u N`. For two elements `U,V` with
constant norm, the two coefficients of `u` in `UV` and `U star(V)`
have a product of controlled degree. Their sum has larger degree than
`N` whenever the real coefficient of `V` is nonconstant. This gives
a polynomial descent without passing to a completed function field.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] {P : T[X]}

theorem norm_formula (U : Double P) :
    U.norm = U.re ^ 2 - P * U.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

theorem im_sum (U V : Double P) :
    (U * V).im + (U * star V).im = 2 * U.im * V.re := by
  rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

theorem im_product (U V : Double P) :
    (U * V).im * (U * star V).im = U.im ^ 2 * V.norm - V.im ^ 2 * U.norm := by
  rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star, QuadraticAlgebra.im_star, norm_formula, norm_formula]
  ring

theorem star_eq_of_im_zero {U : Double P} (hu : U.im = 0) : star U = U := by
  rw [QuadraticAlgebra.ext_iff, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  simp [hu]

variable [IsDomain T] [CharZero T]

/-- At least one of the two products has zero or strictly smaller
coefficient of the quadratic generator. -/
theorem descent_step (U V : Double P) (hu : U.im ≠ 0) (hv : 0 < V.re.natDegree)
    (hu' : U.norm.natDegree = 0) (hv' : V.norm.natDegree = 0)
    (hle : V.im.natDegree ≤ U.im.natDegree) :
    ((U * V).im = 0 ∨ (U * V).im.natDegree < U.im.natDegree) ∨
      ((U * star V).im = 0 ∨ (U * star V).im.natDegree < U.im.natDegree) := by
  by_contra! h
  have ha := natDegree_add_le (U * V).im (U * star V).im
  rw [im_sum, natDegree_mul (mul_ne_zero two_ne_zero hu) (ne_zero_of_natDegree_gt hv),
    natDegree_mul two_ne_zero hu, natDegree_ofNat] at ha
  have hb : ((U * V).im * (U * star V).im).natDegree ≤ 2 * U.im.natDegree := by
    rw [im_product]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, hv', add_zero]
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_pow, hu', add_zero]
      exact Nat.mul_le_mul_left _ hle
  rw [natDegree_mul h.1.1 h.2.1] at hb
  omega

/-- A minimal nonconstant solution of a constant norm equation controls
all the others up to conjugation and scalar factors. -/
theorem balance (V : Double P) (hv : 0 < V.re.natDegree) (hv' : V.norm.natDegree = 0)
    (hmin : ∀ Z : Double P, Z.im ≠ 0 → Z.norm.natDegree = 0 → V.im.natDegree ≤ Z.im.natDegree)
    (U : Double P) (hu : U.norm.natDegree = 0) :
    ∃ r s : ℕ, U * V ^ r * star V ^ s = star U * star V ^ r * V ^ s := by
  suffices ∃ r s : ℕ, (U * V ^ r * star V ^ s).im = 0 by
    obtain ⟨r, s, h⟩ := this
    refine ⟨r, s, (star_eq_of_im_zero h).symm.trans ?_⟩
    rw [star_mul, star_mul, star_pow, star_pow, star_star]
    ac_rfl
  generalize he : U.im.natDegree = n
  induction n using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases hz : U.im = 0
    · exact ⟨0, 0, by simpa using hz⟩
    have H (Z : Double P) (hZ : Z.norm.natDegree = 0)
        (h : Z.im = 0 ∨ Z.im.natDegree < U.im.natDegree) :
        ∃ r s : ℕ, (Z * V ^ r * star V ^ s).im = 0 := by
      rcases h with h | h
      · exact ⟨0, 0, by simpa using h⟩
      · exact ih _ (h.trans_eq he) Z hZ rfl
    rcases descent_step U V hz hv hu hv' (hmin U hz hu) with h | h
    · have hZ : (U * V).norm.natDegree = 0 := by
        rw [map_mul]
        exact Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by simp [hu, hv']))
      obtain ⟨r, s, hrs⟩ := H _ hZ h
      refine ⟨r + 1, s, ?_⟩
      rw [pow_succ', ← mul_assoc, hrs]
    · have hZ : (U * star V).norm.natDegree = 0 := by
        rw [map_mul, QuadraticAlgebra.norm_star]
        exact Nat.eq_zero_of_le_zero (natDegree_mul_le.trans (by simp [hu, hv']))
      obtain ⟨r, s, hrs⟩ := H _ hZ h
      refine ⟨r, s + 1, ?_⟩
      rw [pow_succ', ← mul_assoc, mul_right_comm U, hrs]

end KorasRussell.Discriminant
