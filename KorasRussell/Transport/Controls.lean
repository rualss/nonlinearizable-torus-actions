module

public import KorasRussell.Transport.Choose

/-! # First-order estimates for paths of matrices -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Jet Polynomial Quadric

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  {L : Subalgebra k R} {p : Surface R} {f g : R[X]}

theorem Controlled.one (h : Contains L p) : Controlled L p 1 := by
  rw [← map_one (C : R →+* R[X])]
  exact const h L.one_mem

theorem Controlled.two (h : Contains L p) : Controlled L p 2 := by
  rw [← map_ofNat (C : R →+* R[X]) 2]
  exact const h (L.natCast_mem _)

theorem Controlled.path (hx : eval 0 f ∈ L) (hd : dot f ∈ L) (h : Contains L p) :
    Controlled L p f := ⟨hx,h.simple hd⟩

theorem Controlled.product (h : Contains L p)
    (hx : Simple L p (eval 0 f)) (hd : p.x*dot f ∈ L)
    (hg : ∃ a ∈ L, eval 0 g = p.x*a) (hdg : dot g ∈ L) :
    Controlled L p (f*g) := by
  obtain ⟨a,ha,he⟩ := hg
  constructor
  · rw [eval_mul, he, mul_left_comm, ← mul_assoc]
    exact L.mul_mem hx.x ha
  · rw [dot_mul, he, mul_left_comm (dot f), ← mul_assoc p.x]
    exact (hx.mul hdg).add (h.simple (L.mul_mem hd ha))

/-- Control of the three observable matrix entries. -/
structure MatrixControl (L : Subalgebra k R) (p : Surface R) (q : Frame R[X]) : Prop where
  d : Controlled L p q.d
  x : Controlled L p q.x
  v : Controlled L p q.v

namespace MatrixControl
variable {q : Frame R[X]} {a b c d : R[X]}

theorem act (h : MatrixControl L p q) (ha : Controlled L p a) (hb : Controlled L p b)
    (hc : Controlled L p c) (hd : Controlled L p d) : MatrixControl L p (q.act a b c d) := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  constructor <;> simp only [Frame.act]
  all_goals
    repeat' first
      | assumption
      | apply Controlled.add
      | apply Controlled.mul
      | apply Controlled.sub

theorem lower (h : MatrixControl L p q) (hp : Contains L p) (hc : Controlled L p c) :
    MatrixControl L p (q.lower c) := by
  exact ⟨h.d.sub (hc.mul h.x), h.x,
    (h.v.add (((Controlled.two hp).mul hc).mul h.d)).sub (hc.sq.mul h.x)⟩

theorem twist (h : MatrixControl L p q) (hp : Contains L p)
    (ha : Controlled L p a) (hb : Controlled L p b) (hc : Controlled L p c) :
    MatrixControl L p (q.twist a b c) := by
  rw [twist_act]
  exact h.act ((Controlled.one hp).add ((hc.mul ha).mul hb)) (hc.mul ha.sq)
    (hc.neg.mul hb.sq) ((Controlled.one hp).sub ((hc.mul ha).mul hb))

end MatrixControl

namespace Perturbation
variable {A b bi a ξ ζ : R}

theorem x_second (h : Contains L p) (hA : A ∈ L) (hb : b ∈ L)
    (hi : bi ∈ L) (ha : a ∈ L) (hz : ζ ∈ L) :
    p.x * constantSecond (p.patch.N A b 1) (p.y*bi^2+a) ζ ∈ L := by
  obtain ⟨hd,hx,hv⟩ := h.n_entries hA hb
  have hh : p.x*(p.y*bi^2+a) ∈ L := ((h.simple_y.mul (L.pow_mem hi 2)).add (h.simple ha)).x
  have hr : p.x*(p.y*bi^2+a)^2 ∈ L := by
    have e : p.x*(p.y*bi^2+a)^2 =
        p.patch.j*bi^4 + 2*(p.x*p.y)*bi^2*a + p.x*a^2 := by
      simp only [Surface.patch]
      ring
    rw [e]
    exact L.add_mem (L.add_mem (L.mul_mem h.j (L.pow_mem hi _))
      (L.mul_mem (L.mul_mem (L.mul_mem (L.natCast_mem 2) h.simple_y.x)
        (L.pow_mem hi _)) ha)) (L.mul_mem h.x (L.pow_mem ha _))
  unfold constantSecond
  rw [mul_sub,mul_add,mul_left_comm p.x,← mul_assoc p.x _ ζ,mul_left_comm p.x _ (p.y*bi^2+a)]
  exact L.sub_mem (L.add_mem (L.mul_mem hv hr)
    (L.mul_mem (L.mul_mem (L.mul_mem (L.natCast_mem 2) hd) hh) hz))
    (L.mul_mem h.x (L.mul_mem hx (L.pow_mem hz _)))

theorem x_parameter (h : Contains L p) (hA : A ∈ L) (hb : b ∈ L)
    (hi : bi ∈ L) (ha : a ∈ L) (hz : ζ ∈ L) {r s : R} (hr : r ∈ L) (hs : s ∈ L) :
    p.x * dot (parameterQ (p.patch.N A b 1) b bi
      (Jet.path p.x (p.y*bi^2+a) r) (Jet.path p.z ζ s)) ∈ L := by
  rw [parameter_dot, mul_left_comm, mul_add]
  have h₁ : p.patch.D₁ b ∈ L := L.sub_mem (L.mul_mem (L.pow_mem hb _)
    (L.sub_mem (L.mul_mem (L.natCast_mem 2) h.v) L.one_mem))
    (L.mul_mem (L.mul_mem (L.natCast_mem 2) hb) h.z)
  have h₂ : p.patch.D₂ b ∈ L := L.add_mem (L.mul_mem (L.mul_mem (L.natCast_mem 2) hb) h.x)
    (L.mul_mem (L.mul_mem (L.natCast_mem 2) (L.pow_mem hb _)) h.z)
  exact L.mul_mem (L.neg_mem hi) (L.add_mem (x_second h hA hb hi ha hz)
    (L.mul_mem h.x (L.add_mem (L.mul_mem h₁ hr) (L.mul_mem h₂ hs))))

theorem controlled_first (h : Contains L p) (hA : A ∈ L) (hb : b ∈ L)
    (hi : bi ∈ L) (ha : a ∈ L) (hz : ζ ∈ L) {r s : R} (hr : r ∈ L) (hs : s ∈ L)
    (hp : Perturbation p b (p.y*bi^2+a) ζ) :
    MatrixControl L p (first p A b bi (p.y*bi^2+a) ζ r s) := by
  let ξ := p.y*bi^2+a
  let u := path p.x ξ r
  let w := path p.z ζ s
  let l := parameterQ (p.patch.N A b 1) b bi u w
  have hξ : Simple L p ξ := (h.simple_y.mul (L.pow_mem hi _)).add (h.simple ha)
  have hl : Simple L p (eval 0 l) := by
    rw [show eval 0 l = _ from hp.parameter_zero A bi r s]
    exact h.simple_y.neg.mul hi
  have hl' : p.x*dot l ∈ L := x_parameter h hA hb hi ha hz hr hs
  have h₂ : (2:R) ∈ L := L.natCast_mem 2
  have h₁₁ : Controlled L p (l*u*w) := by
    rw [mul_assoc]
    apply Controlled.product h hl hl'
    · exact ⟨_,h.z,by simp [u,w]⟩
    · rw [dot_mul,show eval 0 u = _ from head_path _ _ _,show eval 0 w = _ from head_path _ _ _,
        show dot u = ξ from dot_path _ _ _,show dot w = ζ from dot_path _ _ _, mul_comm ξ]
      exact L.add_mem (L.mul_mem h.x hz) hξ.z
  have h₁₂ : Controlled L p (l*u^2) := by
    apply Controlled.product h hl hl'
    · exact ⟨_,h.x,by simp [u,sq]⟩
    · rw [dot_sq,show eval 0 u = _ from head_path _ _ _,show dot u = ξ from dot_path _ _ _,
        mul_assoc]
      exact L.mul_mem h₂ hξ.x
  have h₂₁ : Controlled L p (-l*w^2) := by
    rw [neg_mul]
    apply Controlled.neg
    apply Controlled.product h hl hl'
    · refine ⟨_,L.neg_mem h.v,?_⟩
      simp only [w, eval_pow,head_path,mul_neg]
      exact (neg_eq_iff_eq_neg.mp p.patch.xv.symm)
    · rw [dot_sq,show eval 0 w = _ from head_path _ _ _,show dot w = ζ from dot_path _ _ _]
      exact L.mul_mem (L.mul_mem h₂ h.z) hz
  obtain ⟨hd,hx,hv⟩ := h.n_entries hA hb
  have hc : MatrixControl L p ((p.patch.N A b 1).map C) :=
    ⟨Controlled.const h hd, Controlled.const h hx, Controlled.const h hv⟩
  change MatrixControl _ _ (Frame.twist u w l _)
  rw [twist_act]
  exact hc.act ((Controlled.one h).add h₁₁) h₁₂ h₂₁ ((Controlled.one h).sub h₁₁)

end Perturbation
end KorasRussell.Stable
