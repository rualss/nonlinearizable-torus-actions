module

public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Lifts in the completed ring

Hensel's lemma is applied only before inverting the parameter. All three
lifts have a prescribed reduction. The hypersurface lift is one-variable
because its two partial derivatives satisfy a polynomial Bézout identity.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx
open Polynomial

variable {R : Type*} [CommRing R] {t : R} [HenselianRing R (Ideal.span {t})]

theorem unit_lift {a : R} (ha : t ∣ a-1) : ∃ i : R, a*i = 1 ∧ t ∣ i-1 := by
  have h : IsUnit a := Ideal.isUnit_of_sub_one_mem_jacobson a
    (HenselianRing.jac (I := Ideal.span {t}) (Ideal.mem_span_singleton.mpr ha))
  obtain ⟨i, hi⟩ := h.exists_right_inv
  obtain ⟨r, hr⟩ := ha
  exact ⟨i, hi, -r*i, by linear_combination hi - i*hr⟩

theorem inverse_sqrt (h₂ : IsUnit (2 : R)) {a : R} (ha : t ∣ a-1) :
    ∃ r : R, a*r^2 = 1 ∧ t ∣ r-1 := by
  let f : R[X] := C a * X^2 - 1
  let I := Ideal.span {t}
  have h : f.eval 1 ∈ I := by
    simpa [f, I, Ideal.mem_span_singleton] using ha
  have he : f.derivative.eval 1 = a*2 := by simp [f]; ring
  have hi : IsUnit (Ideal.Quotient.mk I (f.derivative.eval 1)) := by
    have hu : Ideal.Quotient.mk I a = 1 := by
      rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact ha
    rw [he, map_mul, hu, one_mul]
    exact h₂.map _
  obtain ⟨r, hr, h₁⟩ := HenselianRing.exists_isRoot h hi
  exact ⟨r, by simpa [IsRoot.def, f, sub_eq_zero] using hr, Ideal.mem_span_singleton.mp h₁⟩

/-- Lift the pair `x,y` while keeping the third coordinate unchanged. -/
theorem lift_pair (x y z δ : R) (h : t ∣ x + x^2*y + z^2 + δ) :
    ∃ X Y : R, X + X^2*Y + z^2 = -δ ∧ t ∣ X-x ∧ t ∣ Y-y := by
  let P := C x + C (1-2*x*y) * X
  let Q := C y + C (4*y^2) * X
  let f := P + P^2 * Q + C (z^2 + δ)
  have he : f.eval 0 ∈ Ideal.span {t} := by
    simpa [P, Q, f, Ideal.mem_span_singleton, add_assoc] using h
  have hd : f.derivative.eval 0 = 1 := by
    simp [f, P, Q, derivative_pow]
    ring
  obtain ⟨u, hu, ht⟩ := HenselianRing.exists_isRoot he (by rw [hd, map_one]; exact isUnit_one)
  have hh : t ∣ u := Ideal.mem_span_singleton.mp (by rwa [sub_zero] at ht)
  refine ⟨P.eval u, Q.eval u, ?_, ?_, ?_⟩
  · rw [IsRoot.def, show f = _ from rfl, eval_add, eval_add, eval_mul, eval_pow, eval_C,
      ← add_assoc] at hu
    exact eq_neg_of_add_eq_zero_left hu
  · simp only [P, eval_add, eval_mul, eval_C, eval_X, add_sub_cancel_left]
    exact hh.mul_left _
  · simp only [Q, eval_add, eval_mul, eval_C, eval_X, add_sub_cancel_left]
    exact hh.mul_left _

end KorasRussell.Approx
