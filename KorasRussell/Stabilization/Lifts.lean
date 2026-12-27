module

public import KorasRussell.Stabilization.Completion

/-!
# Lifting the special surface

A single Hensel argument gives both an exact copy of the central
surface in the completed ring and a target with arbitrary positive
exponent. The free variables do not enter these coordinates.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx Quadric

/-- A point of the surface at parameter zero. -/
structure Surface (R : Type*) [CommRing R] where
  x : R
  y : R
  z : R
  rel : x + x^2*y + z^2 = 0

def Surface.map {R S : Type*} [CommRing R] [CommRing S] (p : Surface R) (f : R →+* S) :
    Surface S :=
  ⟨f p.x, f p.y, f p.z, by rw [← map_pow, ← map_mul, ← map_add, ← map_pow,
    ← map_add, p.rel, map_zero]⟩

variable (k : Type*) [Field k] (n : ℕ)

def x₀ := toIntegral k n (KR.x k 2 n 2)
def y₀ := toIntegral k n (KR.y k 2 n 2)
def z₀ := toIntegral k n (KR.z k 2 n 2)

/-- The marked matrix and a chosen second scalar. -/
def baseFrame {R : Type*} [CommRing R] (x y z w : R) : Frame R :=
  ⟨z,x,1+x*y,0,w⟩

theorem baseQuad {R : Type*} [CommRing R] {x y z w b : R} (h : x+x^2*y+z^2 = -b) :
    (baseFrame x y z w).Quad b := by
  simp only [baseFrame, Frame.Quad]
  linear_combination h

theorem original : x₀ k n + x₀ k n ^ 2 * y₀ k n + z₀ k n ^ 2 = -T k n ^ n := by
  have h := congrArg (toIntegral k n) (KR.rel k 2 n 2)
  rw [map_add, map_add, map_add, map_pow, map_mul, map_pow, map_pow, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem lift_to (hn : 0 < n) (b : Integral k n) (hb : T k n ∣ b) :
    ∃ x y : Integral k n, x+x^2*y+z₀ k n ^ 2 = -b ∧
      T k n ∣ x-x₀ k n ∧ T k n ∣ y-y₀ k n := by
  have := henselian k n
  apply lift_pair
  rw [original]
  exact dvd_add (dvd_neg.mpr (dvd_pow_self _ hn.ne')) hb

/-- Central surface with the prescribed reduction. -/
theorem lift_surface (hn : 0 < n) :
    ∃ p : Surface (Integral k n), p.z = z₀ k n ∧ T k n ∣ p.x-x₀ k n ∧ T k n ∣ p.y-y₀ k n := by
  obtain ⟨x, y, he, hx, hy⟩ := lift_to k n hn 0 (dvd_zero _)
  rw [neg_zero] at he
  exact ⟨⟨x,y,z₀ k n,he⟩, rfl, hx, hy⟩

theorem residue_generated (U : Subalgebra k (Integral k n)) (ht : ∀ a, T k n*a ∈ U)
    (hx : x₀ k n ∈ U) (hy : y₀ k n ∈ U) (hz : z₀ k n ∈ U) :
    ∀ a : Integral k n, a ∈ U := by
  intro a
  obtain ⟨r, hr⟩ := ComplexityTwo.Gluing.completion_density (KR.t k 2 n 2) 1 a
  rw [pow_one] at hr
  apply mem_congr ht hr
  clear hr
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {equation k 2 n 2}) r
  let f := (toIntegral k n).comp (KR.proj k 2 n 2)
  change f p ∈ U
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show f (MvPolynomial.C c) = _ from f.commutes c]
    exact U.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact U.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply U.mul_mem hp
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · change T k n ∈ U
      simpa only [mul_one] using ht 1

theorem base_spans {w : Integral k n} (hw : T k n ∣ w-y₀ k n) :
    Spans k (T k n) (baseFrame (x₀ k n) (y₀ k n) (z₀ k n) w) :=
  fun U ht hd hx _ hy =>
    residue_generated k n U ht hx (mem_congr ht (dvd_sub_comm.mp hw) hy) hd

theorem lift_spans {p : Surface (Integral k n)} (hz : p.z = z₀ k n)
    (hx : T k n ∣ p.x-x₀ k n) (hy : T k n ∣ p.y-y₀ k n) :
    Spans k (T k n) (baseFrame p.x p.y p.z p.y) := by
  intro U ht hd hX _ hY
  exact residue_generated k n U ht (mem_congr ht (dvd_sub_comm.mp hx) hX)
    (mem_congr ht (dvd_sub_comm.mp hy) hY) (hz ▸ (show p.z ∈ U from hd))

end KorasRussell.Stable
