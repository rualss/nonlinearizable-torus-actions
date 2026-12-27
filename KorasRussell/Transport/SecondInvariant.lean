module

public import KorasRussell.Transport.Perturbation

/-!
# The second invariant and the second-order freedom

A determinant identity eliminates the need to differentiate a long
matrix product. It gives the first variation modulo Z−b and the effect
of changing the second coefficients in a single calculation.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet Quadric

variable {R : Type*} [CommRing R]

def mismatch (A b u w a : R) := u*a - A*u^2 - w^2*(w-b)^2
def auxiliary (b u w : R) (q : Frame R) := u*q.d-q.x*w+b*w*(w-b)

theorem mismatch_identity {A b : R} {q : Frame R} (hq : q.Quad (A*b^2)) (u w : R) :
    b^2 * mismatch A b u w q.x = q.x*(q.pairing u w + b^2*u) +
      auxiliary b u w q * (auxiliary b u w q - 2*b*w*(w-b)) := by
  unfold Frame.Quad at hq
  unfold mismatch auxiliary Frame.pairing
  linear_combination -u^2*hq

theorem auxiliary_twist (q : Frame R) (u w b l : R) :
    auxiliary b u w (q.twist u w l) =
      auxiliary b u w q + l*u*q.pairing u w := by
  simp only [auxiliary, Frame.twist, Frame.pairing]
  ring

theorem invariantQ_eq (q : Frame R) (b : R) (u w : R[X]) :
    invariantQ q b u w = (q.map C).pairing u w + C b ^ 2 * u := by
  simp only [invariantQ, Frame.map, Frame.pairing, map_ofNat, map_mul, map_pow]

namespace Perturbation
variable {p : Surface R} {b ξ ζ bi : R}

def aux (p : Surface R) (A b bi ξ ζ r s : R) : R[X] :=
  auxiliary (C b) (path p.x ξ r) (path p.z ζ s) (first p A b bi ξ ζ r s)

def error (p : Surface R) (A b bi ξ ζ r s : R) : R[X] :=
  mismatch (C A) (C b) (path p.x ξ r) (path p.z ζ s) (first p A b bi ξ ζ r s).x

theorem first_x (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A r s : R) :
    eval 0 (first p A b bi ξ ζ r s).x = A*p.x - (p.z-b)^2*p.patch.v :=
  (congrArg Frame.x (h.eval_first hb A r s)).trans (p.patch.middle_x _ _)

theorem aux_zero (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A r s : R) :
    eval 0 (aux p A b bi ξ ζ r s) = 0 := by
  have hd : eval 0 (first p A b bi ξ ζ r s).d = (p.patch.N A b p.patch.v).d :=
    congrArg Frame.d (h.eval_first hb A r s)
  have hx : eval 0 (first p A b bi ξ ζ r s).x = (p.patch.N A b p.patch.v).x :=
    congrArg Frame.x (h.eval_first hb A r s)
  simp only [aux, auxiliary, eval_add, eval_mul, eval_sub, head_path, eval_C, hd, hx]
  change p.patch.x * _ - _ * p.patch.z + b * p.patch.z * (p.patch.z - b) = 0
  linear_combination (p.patch.on_column A b p.patch.v).1 + b*p.patch.xv

theorem error_zero (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A r s : R) :
    eval 0 (error p A b bi ξ ζ r s) = 0 := by
  simp only [error, mismatch, eval_sub, eval_mul, eval_pow, eval_C, head_path, h.first_x hb]
  change p.patch.x * (A*p.patch.x-(p.patch.z-b)^2*p.patch.v) -
    A*p.patch.x^2 - p.patch.z^2*(p.patch.z-b)^2 = 0
  linear_combination -(p.patch.z-b)^2*p.patch.xv

theorem error_identity (p : Surface R) (A b bi ξ ζ r s : R) :
    let q := first p A b bi ξ ζ r s
    let K := aux p A b bi ξ ζ r s
    let w := path p.z ζ s
    let Q := invariantQ (p.patch.N A b 1) b (path p.x ξ r) w
    C b ^ 2 * error p A b bi ξ ζ r s =
      q.x*Q + K*(K-2*C b*w*(w-C b)) := by
  intro q K w Q
  let u := path p.x ξ r
  let l := parameterQ (p.patch.N A b 1) b bi u w
  have h := (p.patch.N_quad A b 1).map (C : R →+* R[X])
  rw [map_mul, map_pow] at h
  have hh : q.Quad (C A*C b^2) := h.twist u w l
  have he : Q = q.pairing u w + C b^2*u := by
    change invariantQ _ _ _ _ = (((p.patch.N A b 1).map C).twist u w l).pairing u w + _
    rw [Frame.pairing_twist, invariantQ_eq]
  rw [he]
  exact mismatch_identity hh u w

theorem error_dot (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A r s : R) :
    b^2 * dot (error p A b bi ξ ζ r s) =
      (A*p.x - (p.z-b)^2*p.patch.v)*p.y -
      2*b*p.z*(p.z-b) * dot (aux p A b bi ξ ζ r s) := by
  have h' := congrArg dot (error_identity p A b bi ξ ζ r s)
  rw [dot_mul, dot_add, dot_mul, dot_mul, h.aux_zero hb,
    invariant_zero p A b (head_path _ _ _) (head_path _ _ _),
    invariant_dot p A b (head_path _ _ _) (head_path _ _ _),
    dot_path, dot_path, h.slope, h.first_x hb, eval_pow, eval_C,
    eval_sub, h.aux_zero hb] at h'
  simp only [mul_zero, zero_mul, zero_add, add_zero, eval_mul, eval_sub, eval_C, h.error_zero hb,
    head_path, show eval (0:R) (2 : R[X]) = 2 from map_ofNat (evalRingHom 0) 2] at h'
  linear_combination h'

end Perturbation
end KorasRussell.Stable
