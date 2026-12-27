module

public import KorasRussell.Transport.Jets

/-!
# Control of the missing coordinate

The intermediate subalgebra contains X, Z, V, H and J. It need not
contain Y. The first variation is controlled by multiplication by
X, Z and V−1, while higher coefficients have a uniform bound after
multiplication by a power of Z.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

structure Contains (L : Subalgebra k R) (p : Surface R) : Prop where
  x : p.x ∈ L
  z : p.z ∈ L
  v : p.patch.v ∈ L
  h : p.patch.h ∈ L
  j : p.patch.j ∈ L

/-- Uniform pole bound on every coefficient of a path. -/
def Pole (L : Subalgebra k R) (z : R) (m : ℕ) (f : R[X]) : Prop :=
  ∀ i, z^m * f.coeff i ∈ L

namespace Pole
variable {L : Subalgebra k R} {z : R} {m n : ℕ} {f g : R[X]}

theorem mono (hf : Pole L z m f) (hz : z ∈ L) (hm : m ≤ n) : Pole L z n f := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hm
  intro j
  rw [pow_add,mul_comm (z^m),mul_assoc]
  exact L.mul_mem (L.pow_mem hz i) (hf _)

theorem const {x : R} (h : x ∈ L) : Pole L z 0 (C x) := by
  intro i
  rw [pow_zero, one_mul,coeff_C]
  split
  · exact h
  · exact L.zero_mem

theorem var (L : Subalgebra k R) (z : R) : Pole L z 0 X := by
  intro i
  rw [pow_zero, one_mul,coeff_X]
  split
  · exact L.one_mem
  · exact L.zero_mem

theorem add (hf : Pole L z m f) (hg : Pole L z m g) : Pole L z m (f+g) := by
  intro i
  rw [coeff_add, mul_add]
  exact L.add_mem (hf _) (hg _)

theorem sub (hf : Pole L z m f) (hg : Pole L z m g) : Pole L z m (f-g) := by
  intro i
  rw [coeff_sub, mul_sub]
  exact L.sub_mem (hf _) (hg _)

theorem mul (hf : Pole L z m f) (hg : Pole L z n g) : Pole L z (m+n) (f*g) := by
  intro i
  rw [coeff_mul,Finset.mul_sum]
  apply L.sum_mem
  intro a _
  rw [pow_add,mul_mul_mul_comm]
  exact L.mul_mem (hf _) (hg _)

theorem sq (hf : Pole L z m f) : Pole L z (m+m) (f^2) := by rw [_root_.sq]; exact hf.mul hf

theorem tail (hf : Pole L z m f) : Pole L z m f.divX := by
  intro i
  rw [coeff_divX]
  exact hf _

theorem left {a : R} (hf : Pole L z m f) (ha : a ∈ L) : Pole L z m (C a*f) := by
  simpa only [zero_add] using (Pole.const ha).mul hf

theorem path_zero {x y r : R} (hx : x ∈ L) (hy : y ∈ L) (hr : r ∈ L) :
    Pole L z 0 (path x y r) :=
  ((Pole.const hx).add ((var L z).mul (Pole.const hy))).add
    ((var L z).sq.mul (Pole.const hr))

theorem path_one {x y r : R} (hz : z ∈ L) (hx : x ∈ L) (hy : z*y ∈ L) (hr : r ∈ L) :
    Pole L z 1 (path x y r) := by
  have hc : Pole L z 1 (C y) := by
    intro i
    rw [pow_one, coeff_C]
    split
    · exact hy
    · simp
  exact (((Pole.const hx).mono hz (by decide : 0 ≤ 1)).add ((var L z).mul hc)).add
    (((var L z).sq.mul (Pole.const hr)).mono hz (by decide))

end Pole

variable {L : Subalgebra k R} {p : Surface R} {a b : R} {f g : R[X]}

/-- The coefficient has no pole after multiplying by any of the three
generators of the ideal of the missing divisor. -/
def Simple (L : Subalgebra k R) (p : Surface R) (a : R) : Prop :=
  ∀ x ∈ ({p.x,p.z,p.patch.v-1} : Set R), x*a ∈ L

theorem Contains.simple (h : Contains L p) (ha : a ∈ L) : Simple L p a := by
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact L.mul_mem h.x ha
  · exact L.mul_mem h.z ha
  · exact L.mul_mem (L.sub_mem h.v L.one_mem) ha

theorem Contains.simple_y (h : Contains L p) : Simple L p p.y := by
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · simpa only [Surface.patch, add_sub_cancel_left] using L.sub_mem h.v L.one_mem
  · exact h.h
  · rw [show (p.patch.v-1)*p.y = p.patch.j by simp [Surface.patch]; ring]
    exact h.j

theorem Simple.x (ha : Simple L p a) : p.x*a ∈ L := ha _ (by simp)
theorem Simple.z (ha : Simple L p a) : p.z*a ∈ L := ha _ (by simp)
theorem Simple.v (ha : Simple L p a) : (p.patch.v-1)*a ∈ L := ha _ (by simp)

theorem Simple.add (ha : Simple L p a) (hb : Simple L p b) : Simple L p (a+b) :=
  fun x hx => by rw [mul_add]; exact L.add_mem (ha x hx) (hb x hx)

theorem Simple.sub (ha : Simple L p a) (hb : Simple L p b) : Simple L p (a-b) :=
  fun x hx => by rw [mul_sub]; exact L.sub_mem (ha x hx) (hb x hx)

theorem Simple.neg (ha : Simple L p a) : Simple L p (-a) :=
  fun x hx => by rw [mul_neg]; exact L.neg_mem (ha x hx)

theorem Simple.mul (ha : Simple L p a) (hb : b ∈ L) : Simple L p (a*b) :=
  fun x hx => by rw [← mul_assoc]; exact L.mul_mem (ha x hx) hb

theorem Simple.left (ha : Simple L p a) (hb : b ∈ L) : Simple L p (b*a) := by
  rw [mul_comm]
  exact ha.mul hb

/-- Membership of the constant term and control of the linear coefficient. -/
structure Controlled (L : Subalgebra k R) (p : Surface R) (f : R[X]) : Prop where
  value : eval 0 f ∈ L
  slope : Simple L p (dot f)

namespace Controlled

theorem const (h : Contains L p) (ha : a ∈ L) : Controlled L p (C a) :=
  ⟨by rwa [eval_C], by rw [dot_C]; exact h.simple L.zero_mem⟩

theorem add (hf : Controlled L p f) (hg : Controlled L p g) : Controlled L p (f+g) :=
  ⟨by rw [eval_add]; exact L.add_mem hf.value hg.value, by rw [dot_add]; exact hf.slope.add hg.slope⟩

theorem sub (hf : Controlled L p f) (hg : Controlled L p g) : Controlled L p (f-g) :=
  ⟨by rw [eval_sub]; exact L.sub_mem hf.value hg.value, by rw [dot_sub]; exact hf.slope.sub hg.slope⟩

theorem neg (hf : Controlled L p f) : Controlled L p (-f) :=
  ⟨by rw [eval_neg]; exact L.neg_mem hf.value, by rw [dot_neg]; exact hf.slope.neg⟩

theorem mul (hf : Controlled L p f) (hg : Controlled L p g) : Controlled L p (f*g) :=
  ⟨by rw [eval_mul]; exact L.mul_mem hf.value hg.value, by
    rw [dot_mul]; exact (hg.slope.left hf.value).add (hf.slope.mul hg.value)⟩

theorem sq (hf : Controlled L p f) : Controlled L p (f^2) := by rw [_root_.sq]; exact hf.mul hf

theorem pow (h : Contains L p) (hf : Controlled L p f) (m : ℕ) : Controlled L p (f^m) := by
  induction m with
  | zero => rw [pow_zero, ← map_one (C : R →+* R[X])]; exact const h L.one_mem
  | succ m ih => rw [pow_succ]; exact ih.mul hf

end Controlled
end KorasRussell.Stable
