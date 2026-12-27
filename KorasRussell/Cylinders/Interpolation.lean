module

public import KorasRussell.Cylinders.Shears
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Comparing the two second-order errors

Suppose `Q = step a b v P`. An affine line over the polynomial ring joins
`(v,P)` and `(-v,Q)` at parameter values 0 and v. On the line, the first-order
error of the forward half is divisible by the square of the varying shear
parameter. If `v^3 = 0`, evaluation at the two ends gives equal errors.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Compatibility of a scalar reciprocal with a change of ring. -/
theorem map_weight (f : R →+* S) {n : ℕ} {a : R} (ha : 4 * (n : R) * a = 1) :
    4 * (n : S) * f a = 1 := by
  simpa only [map_mul, map_natCast, map_ofNat, map_one] using congrArg f ha

/-- The error of the linear approximation for the cusp polynomial. -/
def jetError (p q : ℕ) (a b v : R) (P : Point R) : R :=
  cusp p q (forward a b v P) - (1-v*P.y) * cusp p q P

theorem map_jetError (f : R →+* S) (p q : ℕ) (a b v : R) (P : Point R) :
    f (jetError p q a b v P) = jetError p q (f a) (f b) (f v) (P.map f) := by
  simp only [jetError, map_sub, map_cusp, map_forward, map_one, map_mul]
  rfl

variable {p q : ℕ} {a b v : R}

theorem sq_dvd_jetError (ha : 4 * (p : R) * a = 1) (hb : 4 * (q : R) * b = 1)
    (v : R) (P : Point R) : v^2 ∣ jetError p q a b v P := by
  let f := Ideal.Quotient.mk (Ideal.span {v^2})
  have hv : (f v)^2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = 0
  rw [map_jetError, jetError, forward_jet (map_weight f ha) (map_weight f hb) hv, sub_self]

private def shift (P : Point R) (v : R) (D : Point R) : Point R :=
  ⟨P.y + v * D.y, P.z + v * D.z, P.t + v * D.t⟩

private theorem step_shift (a b v : R) (P : Point R) :
    ∃ D : Point R, step a b v P = shift P v D := by
  let f := Ideal.Quotient.mk (Ideal.span {v})
  have hv : f v = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hs : (step a b v P).map f = P.map f := by
    rw [map_step, hv, step_zero]
  have h {x y : R} (hxy : f x = f y) : ∃ w, x = y + v*w := by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hxy)
    exact ⟨w, by linear_combination hw⟩
  obtain ⟨dy, hy⟩ := h (x := (step a b v P).y) (y := P.y) (congrArg Point.y hs)
  obtain ⟨dz, hz⟩ := h (x := (step a b v P).z) (y := P.z) (congrArg Point.z hs)
  obtain ⟨dt, ht⟩ := h (x := (step a b v P).t) (y := P.t) (congrArg Point.t hs)
  exact ⟨⟨dy, dz, dt⟩, Point.ext hy hz ht⟩

theorem step_y_dvd (a b v : R) (P : Point R) : v ∣ (step a b v P).y - P.y := by
  obtain ⟨D, hD⟩ := step_shift a b v P
  rw [hD]
  exact ⟨D.y, by simp only [shift, add_sub_cancel_left]⟩

private theorem compare_errors (ha : 4 * (p : R) * a = 1) (hb : 4 * (q : R) * b = 1)
    (hv : v^3 = 0) (P D : Point R) :
    jetError p q a b v P = jetError p q a b (-v) (shift P v D) := by
  let L : Point R[X] := shift (P.map C) X (D.map C)
  let u := C v - 2*X
  obtain ⟨B, hB⟩ := sq_dvd_jetError (map_weight C ha) (map_weight C hb) u L
  have he (r : R) : jetError p q a b (v - 2*r) (shift P r D) = (v - 2*r)^2 * B.eval r := by
    have h := congrArg (evalRingHom r) hB
    rw [map_jetError, map_mul, map_pow] at h
    simpa only [coe_evalRingHom, u, L, shift, Point.map, eval_add, eval_mul, eval_C,
      eval_X, eval_sub, eval_ofNat] using h
  have h₀ : jetError p q a b v P = v^2 * B.eval 0 := by
    simpa [shift] using he 0
  have h₁ : jetError p q a b (-v) (shift P v D) = v^2 * B.eval v := by
    simpa only [show v-2*v = -v by ring, neg_sq] using he v
  obtain ⟨c, hc⟩ := sub_dvd_eval_sub v 0 B
  rw [h₀, h₁]
  linear_combination -v^2 * hc - c * hv

/-- Exact change of the cusp on a nilpotent thickening. -/
theorem step_cusp (ha : 4 * (p : R) * a = 1) (hb : 4 * (q : R) * b = 1)
    (hv : v^3 = 0) (P : Point R) (hP : v^2 * cusp p q P = 0) :
    cusp p q (step a b v P) = (1-2*v*P.y) * cusp p q P := by
  obtain ⟨D, hD⟩ := step_shift a b v P
  have h := compare_errors ha hb hv P D
  rw [← hD, jetError, jetError, forward_step] at h
  let Q := step a b v P
  have hy : Q.y = P.y + v*D.y := congrArg Point.y hD
  have h₁ : (1+v*Q.y) * cusp p q Q = (1-v*P.y) * cusp p q P := by
    dsimp only [Q]
    linear_combination h
  have h₂ : (1+v*Q.y) * ((1-2*v*P.y) * cusp p q P) = (1-v*P.y) * cusp p q P := by
    rw [hy]
    linear_combination (D.y - 2*P.y^2 - 2*v*P.y*D.y) * hP
  have h₃ : (1-v*Q.y+(v*Q.y)^2) * (1+v*Q.y) = 1 := by
    linear_combination Q.y^3 * hv
  have h₄ := congrArg ((1-v*Q.y+(v*Q.y)^2) * ·) (h₁.trans h₂.symm)
  simpa only [← mul_assoc, h₃, one_mul] using h₄

end KorasRussell.Cylinders
