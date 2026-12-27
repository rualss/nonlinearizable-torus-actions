module

public import KorasRussell.Transport.Surface

/-!
# The two rank-one conjugations on the central surface

The first column changes the path parameter from one to V. A lower
change of basis carries the second column to (Z,q), where q is affine
in the first free variable over the unchanged matrix entry. The second
conjugation brings the parameter to zero.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Quadric

variable {R : Type*} [CommRing R]

theorem twist_act (a b u : R) (q : Frame R) :
    q.twist a b u = q.act (1+u*a*b) (u*a^2) (-u*b^2) (1-u*a*b) := by
  ext <;> simp only [Frame.twist, Frame.pairing, Frame.act] <;> ring

theorem twist_lower (f a b u : R) (q : Frame R) :
    (q.lower f).twist a (b-f*a) u = (q.twist a b u).lower f := by
  ext <;> simp only [Frame.lower, Frame.twist, Frame.pairing] <;> ring

namespace Patch

variable (p : Patch R)

theorem shift_formula (q : Frame R) (r : R) :
    let S := 2*p.z*q.d + p.x*q.v + p.v*q.x
    q.act (1+r*p.z) (r*p.x) (r*p.v) (1-r*p.z) =
      ⟨q.d + r*(p.x*q.v-p.v*q.x) - r^2*p.z*S,
       q.x + 2*r*(p.z*q.x-p.x*q.d) - r^2*p.x*S,
       q.v + 2*r*(p.v*q.d-p.z*q.v) - r^2*p.v*S, q.u,q.w⟩ := by
  dsimp only [Frame.act]
  ext <;> simp only
  · linear_combination r^2*q.d*p.xv
  · linear_combination r^2*q.x*p.xv
  · linear_combination r^2*q.v*p.xv

theorem shift (A b s r : R) :
    (p.N A b s).act (1+r*p.z) (r*p.x) (r*p.v) (1-r*p.z) = p.N A b (s-b*r) := by
  have h : 2*p.z*(p.N A b s).d + p.x*(p.N A b s).v + p.v*(p.N A b s).x = -b^2 := by
    simp only [N]
    linear_combination 2*(A+s^2)*p.xv - b^2*p.complementary + 2*b*s*p.xh
  rw [shift_formula, h]
  ext <;> simp only [N]
  · linear_combination -r*b^2*p.xj + 2*r*b*s*p.xh
  · linear_combination 2*r*b^2*p.xh + 4*r*b*s*p.xv
  · linear_combination 2*r*b^2*p.zj - 4*r*b*s*p.zh

theorem first_shift (A b s u : R) :
    (p.N A b s).twist p.x p.z u = p.N A b (s-b*(u*p.x)) := by
  rw [twist_act, ← p.shift]
  have h : -u*p.z^2 = u*p.x*p.v := by linear_combination -u*p.xv
  rw [h, show u*p.x^2 = u*p.x*p.x by ring]

theorem second_shift (A b s u : R) :
    (p.N A b s).twist p.z (-p.v) u = p.N A b (s-b*(-u*p.v)) := by
  rw [twist_act, ← p.shift]
  have h : u*p.z^2 = -u*p.v*p.x := by linear_combination u*p.xv
  rw [h, show -u*(-p.v)^2 = -u*p.v*p.v by ring,
    show u*p.z*(-p.v) = -u*p.v*p.z by ring]

theorem last_shift (A b bi f : R) (hb : b*bi=1) :
    ((p.N A b p.v).lower f).twist p.z (-(p.v+f*p.z)) (-bi) =
      (p.N A b 0).lower f := by
  rw [show -(p.v+f*p.z) = -p.v-f*p.z by ring, twist_lower, second_shift, neg_neg,
    ← mul_assoc, hb, one_mul, sub_self]

/-- A choice of the lower change of basis with no additive term in the
second scalar. This makes its multiplier a square. -/
def shear (b bi : R) := (p.z-2*b)*bi^2*p.v

def multiplier (b bi : R) := (p.z-b)^2*bi^2

theorem affine (A b bi : R) (hb : b*bi=1) :
    (A*p.x - (p.N A b p.v).x)*bi^2 = p.v + p.shear b bi*p.z ∧
    p.v + p.shear b bi*p.z = p.multiplier b bi*p.v := by
  rw [p.middle_x]
  unfold shear multiplier
  constructor
  · linear_combination (b*bi+1)*p.v*hb
  · linear_combination -(b*bi+1)*p.v*hb

theorem quadratic (c : R) : c*p.v^2 + (p.target c).x*p.v + p.z^2 = 0 := by
  simp only [target]
  linear_combination p.xv

theorem linear_relation (b bi c : R) (hb : b*bi=1) :
    let q := (p.target c).lower (p.shear b bi)
    (c + p.multiplier b bi*q.x)*p.v + q.d*p.z = 0 := by
  have hh : (p.target c).d*p.z = -((p.target c).x+c)*p.v := by
    simp only [target]
    linear_combination p.xv - c*p.zh
  have hv := (p.affine 0 b bi hb).2
  simp only [Frame.lower]
  linear_combination hh - (p.target c).x*hv

end Patch

theorem Surface.middle (p : Surface R) (A b bi : R) (hb : b*bi=1) :
    (p.patch.N A b 1).twist p.x p.z (-p.y*bi) = p.patch.N A b p.patch.v := by
  change (p.patch.N A b 1).twist p.patch.x p.patch.z _ = _
  rw [Patch.first_shift, show 1 - b*(-p.y*bi*p.patch.x) = p.patch.v by
    simp only [Surface.patch]
    linear_combination p.x*p.y*hb]

end KorasRussell.Stable
