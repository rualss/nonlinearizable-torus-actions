module

public import KorasRussell.Stabilization.Lifts
public import KorasRussell.Quadrics.Conjugation

/-!
# The intermediate surface and its pair of complementary matrices

The five entries below make sense over the smaller ring that need not
contain the coordinate y. All their relations are proved from the original
hypersurface equation before they are used.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Quadric

/-- The five functions shared by the two nilpotent matrices. -/
@[ext] structure Patch (R : Type*) [CommRing R] where
  x : R
  z : R
  v : R
  h : R
  j : R
  xv : x*v = -z^2
  xh : x*h = z*(v-1)
  xj : x*j = (v-1)^2
  zh : z*h = v*(1-v)
  zj : z*j = h*(v-1)
  vj : h^2 + v*j = 0

variable {R S : Type*} [CommRing R] [CommRing S]

def Surface.patch (p : Surface R) : Patch R where
  x := p.x
  z := p.z
  v := 1+p.x*p.y
  h := p.z*p.y
  j := p.x*p.y^2
  xv := by linear_combination p.rel
  xh := by ring
  xj := by ring
  zh := by linear_combination p.y*p.rel
  zj := by ring
  vj := by linear_combination p.y^2*p.rel

namespace Patch

def map (p : Patch R) (f : R →+* S) : Patch S where
  x := f p.x
  z := f p.z
  v := f p.v
  h := f p.h
  j := f p.j
  xv := by rw [← map_mul, p.xv, map_neg, map_pow]
  xh := by rw [← map_mul, p.xh, map_mul, map_sub, map_one]
  xj := by rw [← map_mul, p.xj, map_pow, map_sub, map_one]
  zh := by rw [← map_mul, p.zh, map_mul, map_sub, map_one]
  zj := by rw [← map_mul, p.zj, map_mul, map_sub, map_one]
  vj := by rw [← map_pow, ← map_mul, ← map_add, p.vj, map_zero]

variable (p : Patch R)

theorem complementary : 2*p.z*p.h + p.x*p.j + p.v^2 = 1 := by
  linear_combination p.xj + 2*p.zh

theorem idempotence_error : p.v*(p.v-1)^2 = -p.z^2*p.j := by
  rw [← p.xj, ← mul_assoc, mul_comm p.v, p.xv]

/-- Initial traceless matrix at the path parameter `s`. -/
def N (A b s : R) : Frame R :=
  ⟨(A+s^2)*p.z - b^2*p.h - b*s*(2*p.v-1),
   (A+s^2)*p.x - b^2*p.v + 2*b*s*p.z,
   (A+s^2)*p.v - b^2*p.j + 2*b*s*p.h, 0, 0⟩

/-- Final matrix before the elementary change of basis is removed. -/
def target (c : R) : Frame R :=
  ⟨p.z-c*p.h, p.x-c*p.v, p.v-c*p.j, 0, 0⟩

theorem N_quad (A b s : R) : (p.N A b s).Quad (A*b^2) := by
  simp only [N, Frame.Quad]
  linear_combination (A+s^2)^2*p.xv + b^4*p.vj - (A+s^2)*b^2*p.complementary +
    4*b^2*s^2*p.zh + 2*b*s*(A+s^2)*p.xh - 2*b^3*s*p.zj

theorem target_quad (c : R) : (p.target c).Quad c := by
  simp only [target, Frame.Quad]
  linear_combination p.xv + c^2*p.vj - c*p.complementary

theorem map_N (f : R →+* S) (A b s : R) :
    (p.N A b s).map f = (p.map f).N (f A) (f b) (f s) := by
  ext <;> simp [N, Frame.map, map, map_ofNat]

theorem map_target (f : R →+* S) (c : R) :
    (p.target c).map f = (p.map f).target (f c) := by
  ext <;> simp [target, Frame.map, map]

theorem middle_x (A b : R) :
    (p.N A b p.v).x = A*p.x - (p.z-b)^2*p.v := by
  unfold N
  dsimp only
  linear_combination p.v*p.xv

theorem on_column (A b s : R) :
    (p.N A b s).d * p.x - (p.N A b s).x * p.z = b*s*p.x + b^2*p.z ∧
    (p.N A b s).v * p.x + (p.N A b s).d * p.z = -b*s*p.z + b^2*(p.v-1) := by
  simp only [N]
  constructor
  · linear_combination -2*b*s*p.xv - b^2*p.xh
  · linear_combination (A+s^2)*p.xv - b^2*(p.xj+p.zh) + 2*b*s*p.xh

theorem pairing_data (A b : R) :
    let q := p.N A b 1
    q.pairing p.x p.z + b^2*p.x = 0 ∧
    2*p.x*q.v + 2*q.d*p.z + b^2 = b^2*(2*p.v-1)-2*b*p.z ∧
    2*q.d*p.x - 2*q.x*p.z = 2*b*p.x+2*b^2*p.z := by
  obtain ⟨h₁,h₂⟩ := p.on_column A b 1
  dsimp only [Frame.pairing]
  refine ⟨?_,?_,?_⟩
  · linear_combination p.x*h₂ + p.z*h₁ + b^2*p.xv
  · linear_combination 2*h₂
  · linear_combination 2*h₁

end Patch

theorem Surface.map_patch (p : Surface R) (f : R →+* S) :
    (p.map f).patch = p.patch.map f := by
  ext <;> simp [Surface.map, Surface.patch, Patch.map]

end KorasRussell.Stable
