module

public import KorasRussell.Transport.Sequence

/-!
# First-order prediction from the retained coordinates

We use a comparison path through V with prescribed first variation.
Neither V nor this path is assumed observable. The two polynomial
relations have defects whose linear coefficients belong to the smaller
algebra. An iteration in the observations will correct those defects.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet Approx Quadric

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  {p : Surface R} {L : Subalgebra k R} {t s : R} {P : Powers}

def factor (P : Powers) (t s : R) := t^P.m * (s^P.e)^4

/-- The properties used from the explicit sequence. -/
structure Output (L : Subalgebra k R) (p : Surface R) (P : Powers) (t s : R)
    (r : Frame R[X]) : Prop where
  start : r.map (evalRingHom 0) =
    {p.patch.output P t s with u := p.z, w := p.patch.multiplier (t^P.e) (s^P.e)*p.patch.v}
  matrix : MatrixControl L p r
  du : dot r.u ∈ L
  diff : dot r.w + s^P.j * dot r.x - factor P t s * p.y ∈ L

theorem Input.output (I : Input L p P t s) (h : Contains L p) (ht : t ∈ L) (hs : s ∈ L)
    (hu : t*s=1) {f : R[X]} (hf : Controlled L p f)
    (he : eval 0 f = p.patch.shear (t^P.e) (s^P.e)) :
    Output L p P t s (I.result f) :=
  ⟨I.head_result hu he,I.control_result h ht hs hf,
    by change dot (Jet.path p.z I.z I.v) ∈ L; rw [dot_path]; exact I.hz,
    I.release h ht hs hf⟩

namespace Output

def mult (b bi : R) (z : R[X]) := (z-C b)^2*C (bi^2)
def linear (b bi c : R) (r : Frame R[X]) := C c + mult b bi r.u*r.x

def comparison (p : Surface R) (c ci : R) (r : Frame R[X]) :=
  C p.patch.v - C ci*(r.x-C (p.patch.target c).x)

def linearDefect (p : Surface R) (b bi c ci : R) (r : Frame R[X]) :=
  let E := linear b bi c r
  E*(E*comparison p c ci r+r.d*r.u)

def quadDefect (p : Surface R) (c ci : R) (r : Frame R[X]) :=
  let w := comparison p c ci r
  C c*w^2+r.x*w+r.u^2

def difference (p : Surface R) (b bi c ci : R) (r : Frame R[X]) :=
  r.w - mult b bi r.u*comparison p c ci r

variable {r : Frame R[X]} (h : Output L p P t s r)
include h

theorem start_u : eval 0 r.u = p.z := congrArg Frame.u h.start
theorem start_d : eval 0 r.d = (p.patch.output P t s).d := congrArg Frame.d h.start
theorem start_x : eval 0 r.x = (p.patch.target (t^P.j)).x := congrArg Frame.x h.start
theorem start_w : eval 0 r.w = p.patch.multiplier (t^P.e) (s^P.e)*p.patch.v :=
  congrArg Frame.w h.start

theorem start_mult :
    eval 0 (mult (t^P.e) (s^P.e) r.u) = p.patch.multiplier (t^P.e) (s^P.e) := by
  rw [mult,eval_mul,eval_pow,eval_sub,eval_C,eval_C,h.start_u]
  rfl

theorem start_linear :
    eval 0 (linear (t^P.e) (s^P.e) (t^P.j) r) = p.patch.obstruction P t s := by
  rw [linear,eval_add,eval_C,eval_mul,h.start_x,h.start_mult]
  rfl

theorem start_comparison :
    eval 0 (comparison p (t^P.j) (s^P.j) r) = p.patch.v := by
  rw [comparison,eval_sub,eval_C,eval_mul,eval_sub,eval_C,eval_C,h.start_x,
    sub_self,mul_zero,sub_zero]

omit h in
theorem dot_comparison (p : Surface R) (c ci : R) (r : Frame R[X]) :
    dot (comparison p c ci r) = -(ci*dot r.x) := by simp [comparison]

theorem start_inner (hu : t*s=1) :
    eval 0 (linear (t^P.e) (s^P.e) (t^P.j) r*comparison p (t^P.j) (s^P.j) r+r.d*r.u) = 0 := by
  rw [eval_add,eval_mul,h.start_linear,h.start_comparison,eval_mul,h.start_d,h.start_u]
  exact p.patch.linear_relation _ _ _ (powers_unit hu _)

theorem start_linearDefect (hu : t*s=1) :
    eval 0 (linearDefect p (t^P.e) (s^P.e) (t^P.j) (s^P.j) r) = 0 := by
  rw [linearDefect,eval_mul,h.start_inner hu,mul_zero]

theorem start_quadDefect :
    eval 0 (quadDefect p (t^P.j) (s^P.j) r) = 0 := by
  rw [quadDefect,eval_add,eval_add,eval_mul,eval_C,eval_pow,h.start_comparison,eval_mul,
    h.start_x,h.start_comparison,eval_pow,h.start_u]
  exact p.patch.quadratic _

theorem start_difference :
    eval 0 (difference p (t^P.e) (s^P.e) (t^P.j) (s^P.j) r) = 0 := by
  rw [difference,eval_sub,eval_mul,h.start_mult,h.start_comparison,h.start_w,sub_self]

theorem control_u (hp : Contains L p) : Controlled L p r.u :=
  Controlled.path (by rw [h.start_u]; exact hp.z) h.du hp

theorem control_linear (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L) :
    Controlled L p (linear (t^P.e) (s^P.e) (t^P.j) r) :=
  (Controlled.const hp (L.pow_mem ht _)).add
    ((((h.control_u hp).sub (Controlled.const hp (L.pow_mem ht _))).sq.mul
      (Controlled.const hp (L.pow_mem (L.pow_mem hs _) _))).mul h.matrix.x)

theorem control_comparison (hp : Contains L p) (hs : s ∈ L) :
    Controlled L p (comparison p (t^P.j) (s^P.j) r) := by
  constructor
  · rw [h.start_comparison]
    exact hp.v
  · rw [dot_comparison]
    exact (h.matrix.x.slope.left (L.pow_mem hs _)).neg

theorem dot_mult (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L) :
    dot (mult (t^P.e) (s^P.e) r.u) ∈ L := by
  have hh : (2:R) ∈ L := L.natCast_mem 2
  rw [mult,dot_mul_C,dot_sq,eval_sub,eval_C,h.start_u,dot_sub,dot_C,sub_zero]
  exact L.mul_mem (L.mul_mem (L.mul_mem hh (L.sub_mem hp.z (L.pow_mem ht _))) h.du)
    (L.pow_mem (L.pow_mem hs _) _)

theorem dot_linearDefect (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L)
    (hu : t*s=1) : dot (linearDefect p (t^P.e) (s^P.e) (t^P.j) (s^P.j) r) ∈ L := by
  have hm := (((h.control_linear hp ht hs).mul (h.control_comparison hp hs)).add
    (h.matrix.d.mul (h.control_u hp))).slope
  rw [linearDefect,dot_mul,h.start_inner hu,mul_zero,add_zero,h.start_linear]
  exact hm.conductor hp (L.pow_mem hs _) (powers_unit hu P.e) (L.pow_mem ht _)

theorem dot_quadDefect (hs : s ∈ L) (hu : t*s=1)
    (hp : Contains L p) : dot (quadDefect p (t^P.j) (s^P.j) r) ∈ L := by
  rw [quadDefect,dot_add,dot_add,dot_C_mul,dot_sq,dot_mul,dot_sq,h.start_x,h.start_comparison,
    dot_comparison,h.start_u]
  have hh : (2:R) ∈ L := L.natCast_mem 2
  convert L.add_mem (L.neg_mem (L.mul_mem (L.pow_mem hs P.j) h.matrix.x.slope.x))
    (L.mul_mem (L.mul_mem hh hp.z) h.du) using 1
  simp only [Patch.target, show p.patch.x = p.x from rfl]
  linear_combination -p.patch.v*dot r.x*(powers_unit hu P.j)

theorem dot_difference (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L) (hu : t*s=1) :
    dot (difference p (t^P.e) (s^P.e) (t^P.j) (s^P.j) r) - factor P t s*p.y ∈ L := by
  rw [difference,dot_sub,dot_mul,h.start_mult,h.start_comparison,dot_comparison]
  have hm := h.matrix.x.slope.multiplier hp (L.pow_mem hs P.e) (powers_unit hu P.e)
  convert L.sub_mem (L.add_mem h.diff (L.mul_mem (L.pow_mem hs P.j) hm))
    (L.mul_mem (h.dot_mult hp ht hs) hp.v) using 1
  ring

end Output
end KorasRussell.Stable
