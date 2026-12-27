module

public import KorasRussell.Transport.Parameters

/-!
# Two orders of perturbation of the invariant pairing

The first transvection has parameter equal to the negative of a divided
difference. Its constant term gives the required central matrix. Its
linear coefficient can be varied using the second-order terms of the
two scalar paths.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet Quadric

variable {R : Type*} [CommRing R]

def invariantQ (q : Frame R) (b : R) (u w : R[X]) : R[X] :=
  C q.v * u^2 + C (2*q.d) * u*w - C q.x * w^2 + C (b^2)*u

def parameterQ (q : Frame R) (b bi : R) (u w : R[X]) : R[X] :=
  -C bi * (invariantQ q b u w).divX

def applyFirst (q : Frame R) (u w l : R[X]) := (q.map C).twist u w l

theorem invariant_eval (q : Frame R) (b : R) (u w : R[X]) (a : R) :
    eval a (invariantQ q b u w) =
      q.pairing (eval a u) (eval a w) + b^2 * eval a u := by
  simp only [invariantQ, Frame.pairing, eval_add, eval_mul, eval_pow, eval_C, eval_sub]

theorem invariant_zero (p : Surface R) (A b : R) {u w : R[X]}
    (hu : eval 0 u = p.x) (hw : eval 0 w = p.z) :
    eval 0 (invariantQ (p.patch.N A b 1) b u w) = 0 := by
  rw [invariant_eval, hu, hw]
  exact (p.patch.pairing_data A b).1

theorem invariant_dot (p : Surface R) (A b : R) {u w : R[X]}
    (hu : eval 0 u = p.x) (hw : eval 0 w = p.z) :
    dot (invariantQ (p.patch.N A b 1) b u w) = p.patch.D₁ b*dot u + p.patch.D₂ b*dot w := by
  obtain ⟨_,h₁,h₂⟩ := p.patch.pairing_data A b
  let q := p.patch.N A b 1
  change 2*p.x*q.v + 2*q.d*p.z + b^2 = p.patch.D₁ b at h₁
  change 2*q.d*p.x - 2*q.x*p.z = p.patch.D₂ b at h₂
  unfold invariantQ
  rw [dot_add, dot_sub, dot_add, dot_C_mul, dot_sq, dot_mul, eval_mul, eval_C, dot_C_mul,
    dot_C_mul, dot_sq, dot_C_mul, hu, hw]
  change q.v*(2*p.x*dot u) + (2*q.d*p.x*dot w + 2*q.d*dot u*p.z) -
    q.x*(2*p.z*dot w)+b^2*dot u = _
  linear_combination dot u*h₁ + dot w*h₂

def constantSecond (q : Frame R) (a c : R) := q.v*a^2 + 2*q.d*a*c - q.x*c^2

theorem invariant_second (p : Surface R) (A b : R) {u w : R[X]}
    (hu : eval 0 u = p.x) (hw : eval 0 w = p.z) :
    let q := p.patch.N A b 1
    second (invariantQ q b u w) = constantSecond q (dot u) (dot w) +
      (p.patch.D₁ b*second u + p.patch.D₂ b*second w) := by
  intro q
  obtain ⟨_,h₁,h₂⟩ := p.patch.pairing_data A b
  change 2*p.x*q.v + 2*q.d*p.z + b^2 = p.patch.D₁ b at h₁
  change 2*q.d*p.x - 2*q.x*p.z = p.patch.D₂ b at h₂
  unfold invariantQ constantSecond
  rw [second_add, second_sub, second_add, second_C_mul, second_sq, second_mul, eval_mul,
    eval_C, dot_C_mul, second_C_mul, second_C_mul, second_sq, second_C_mul, hu, hw]
  linear_combination second u*h₁ + second w*h₂

/-- Two scalar paths with a fixed first-order condition. -/
structure Perturbation (p : Surface R) (b ξ ζ : R) : Prop where
  slope : p.patch.D₁ b*ξ + p.patch.D₂ b*ζ = p.y

namespace Perturbation
variable {p : Surface R} {b ξ ζ : R}

def first (p : Surface R) (A b bi ξ ζ r s : R) :=
  let u := path p.x ξ r
  let w := path p.z ζ s
  applyFirst (p.patch.N A b 1) u w (parameterQ (p.patch.N A b 1) b bi u w)

theorem parameter_zero (h : Perturbation p b ξ ζ) (A bi r s : R) :
    eval 0 (parameterQ (p.patch.N A b 1) b bi (path p.x ξ r) (path p.z ζ s)) =
      -p.y*bi := by
  rw [parameterQ, eval_mul, eval_neg, eval_C, head_tail,
    invariant_dot p A b (head_path _ _ _) (head_path _ _ _), dot_path, dot_path, h.slope]
  ring

theorem parameter_dot (p : Surface R) (A b bi ξ ζ r s : R) :
    dot (parameterQ (p.patch.N A b 1) b bi (path p.x ξ r) (path p.z ζ s)) =
      -bi*(constantSecond (p.patch.N A b 1) ξ ζ + (p.patch.D₁ b*r + p.patch.D₂ b*s)) := by
  rw [parameterQ, neg_mul, dot_neg, dot_C_mul, dot_tail,
    invariant_second p A b (head_path _ _ _) (head_path _ _ _), dot_path, dot_path,
    second_path, second_path, neg_mul]

theorem eval_first (h : Perturbation p b ξ ζ) {bi : R} (hb : b*bi=1) (A r s : R) :
    (first p A b bi ξ ζ r s).map (evalRingHom 0) = p.patch.N A b p.patch.v := by
  have he : (evalRingHom (0:R)).comp C = RingHom.id R :=
    RingHom.ext fun x => eval_C
  simp only [first, applyFirst, Frame.map_twist, Frame.map_map, he, Frame.map_id,
    coe_evalRingHom, head_path, h.parameter_zero]
  exact p.middle A b bi hb

end Perturbation
end KorasRussell.Stable
