module

public import KorasRussell.Transport.Shifts
public import KorasRussell.Approximation.Newton
public import Mathlib.Tactic.ComputeDegree

/-!
# A quartic equation at the output

The affine change of scalars has multiplier G = (Z-b)²/b². In the
conductor quotient set r = Z²/c and L = A G. The two equations for
L give a monic quartic for V² + r. This avoids extending the ground
ring by a square root of the parameter.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial

variable {R : Type*} [CommRing R]

theorem quartic {A V r L : R} (hq : (L-A-r)^2 = 4*A*r)
    (hl : L*(V^2+r) = A*V) :
    let w := V^2 + r
    w^4 + (-2*(A+V^2)*w^3 + ((A+V^2)^2-2*A*V)*w^2 +
      (-2*A*V*(A-V^2))*w + (A*V)^2) = 0 := by
  dsimp only
  linear_combination (V^2+r)^2*hq +
    (2*(A+r)*(V^2+r) - L*(V^2+r) - A*V)*hl

theorem integral_pair {k : Type*} [CommRing k] [Algebra k R]
    (B : Subalgebra k R) {A V r L : R} (hA : A ∈ B) (hV : V ∈ B)
    (hq : (L-A-r)^2 = 4*A*r) (hl : L*(V^2+r) = A*V) :
    IsIntegral B r ∧ IsIntegral B L := by
  let a : B := ⟨A,hA⟩
  let v : B := ⟨V,hV⟩
  have ha : IsIntegral B A := isIntegral_algebraMap (R := B) (x := a)
  have hv : IsIntegral B V := isIntegral_algebraMap (R := B) (x := v)
  have hw : IsIntegral B (V^2+r) := by
    let P : Polynomial B := X^4 +
      (C (-2*(a+v^2))*X^3 + C ((a+v^2)^2-2*a*v)*X^2 +
        C (-2*a*v*(a-v^2))*X + C ((a*v)^2))
    refine ⟨P, monic_X_pow_add ?_, ?_⟩
    · compute_degree!
    · change aeval (V^2+r) P = 0
      simp only [P, map_add, map_mul, map_pow, aeval_X, aeval_C, map_sub, map_neg, map_ofNat]
      exact quartic hq hl
  have hr : IsIntegral B r := by
    simpa only [add_sub_cancel_left] using hw.sub (hv.pow 2)
  have h4 : IsIntegral B (4 : R) := by
    simpa only [map_ofNat] using (isIntegral_algebraMap (R := B) (A := R) (x := 4))
  have hi : IsIntegral B (L-A-r) :=
    IsIntegral.of_pow (n := 2) (by decide) (by rw [hq]; exact (h4.mul ha).mul hr)
  exact ⟨hr, by simpa only [sub_add_cancel] using (hi.add hr).add ha⟩

theorem finite_pair {k : Type*} [CommRing k] [Algebra k R]
    (B : Subalgebra k R) {A V r L : R} (hA : A ∈ B) (hV : V ∈ B)
    (hq : (L-A-r)^2 = 4*A*r) (hl : L*(V^2+r) = A*V) :
    Module.Finite B (Algebra.adjoin B ({r,L} : Set R)) := by
  obtain ⟨hr,hL⟩ := integral_pair B hA hV hq hl
  apply Algebra.finite_adjoin_of_finite_of_isIntegral (Set.toFinite _)
  intro x hx
  rcases (show x = r ∨ x = L from hx) with rfl | rfl
  · exact hr
  · exact hL

theorem multiplier_square {A b bi c ci z : R} (hb : b*bi=1) (hc : c*ci=1) (ha : A*c=b^2) :
    let G := (z-b)^2*bi^2
    let r := z^2*ci
    (A*G-A-r)^2 = 4*A*r := by
  have h : A*bi^2=ci := by
    linear_combination -A*bi^2*hc + ci*bi^2*ha + ci*(b*bi+1)*hb
  have he : A*((z-b)^2*bi^2)-A-z^2*ci = -2*z*b*ci := by
    have hc' : b^2 * ci = A := by rw [← ha, mul_assoc, hc, mul_one]
    rw [mul_left_comm A, h]
    linear_combination hc'
  dsimp only
  rw [he]
  linear_combination 4*z^2*A*ci*hc - 4*z^2*ci^2*ha

theorem multiplier_equation {c ci G U V z : R} (hc : c*ci=1)
    (he : c+G*U=0) (hq : c*V^2+U*V+z^2=0) :
    G*(V^2+z^2*ci)=V := by
  linear_combination ci*G*hq - ci*V*he - (G*V^2-V)*hc

end KorasRussell.Stable
