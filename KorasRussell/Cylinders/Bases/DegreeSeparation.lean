module

public import KorasRussell.Cylinders.Bases.OrbitBounds
public import Mathlib.Data.Nat.ModEq

/-!
# Separating monomials by their trajectory degrees

On reduced monomials, the two weights together with the trajectory degree
determine all four exponents. The key input is coprimality of p and q.
-/

@[expose] public section
noncomputable section

open Finsupp (weight)

namespace KorasRussell.Bases

variable {p q d m n l : ℕ}

/-- The degree of x^i y^j z^r t^s along trajectories when y is fixed. -/
def timeWeight (m n l : ℕ) (i : Exponent) := i 0*m + i 2*n + i 3*l

theorem DegreePattern.separate (h : DegreePattern p q d m n l)
    (hc : Nat.Coprime p q) {i j : Exponent} (hi : i 2 < p) (hj : j 2 < p)
    (hw : weight (weights p q d) i = weight (weights p q d) j)
    (he : timeWeight m n l i = timeWeight m n l j) : i = j := by
  rw [weight_monomial, weight_monomial] at hw
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (toLex.injective hw)
  have heq : p*(i 1*q+i 3) + i 2*q = p*(j 1*q+j 3) + j 2*q := by
    have hu : i 1*p*q + i 2*q + i 3*p = j 1*p*q + j 2*q + j 3*p := by
      exact_mod_cast h₂
    convert hu using 1 <;> ring
  have hz : i 2 = j 2 := by
    have hmod := congrArg (· % p) heq
    simp only [Nat.mul_add_mod] at hmod
    exact (Nat.ModEq.cancel_right_of_coprime hc hmod).eq_of_lt_of_lt hi hj
  rw [hz] at heq
  have ht := Nat.mul_left_cancel ((Nat.zero_le _).trans_lt hi) (Nat.add_right_cancel heq)
  have h₃ : (i 1 : ℤ)*q + i 3 = (j 1 : ℤ)*q + j 3 := by exact_mod_cast ht
  unfold timeWeight at he
  rw [hz] at he
  have h₄ : (i 0 : ℤ)*m + (j 2 : ℤ)*n + (i 3 : ℤ)*l =
      (j 0 : ℤ)*m + (j 2 : ℤ)*n + (j 3 : ℤ)*l := by exact_mod_cast he
  have hmul : ((d : ℤ)*m - (q : ℤ)*l) * ((i 1 : ℤ) - j 1) = 0 := by
    linear_combination (m : ℤ) * h₁ - (l : ℤ) * h₃ + h₄
  have hc' : (d : ℤ)*m - (q : ℤ)*l ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.growth.ne)
  have hy : i 1 = j 1 := Nat.cast_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc'))
  rw [hy] at h₁ ht
  apply Finsupp.ext
  intro a
  fin_cases a
  · exact (show i 0 = j 0 by omega)
  · exact hy
  · exact hz
  · exact Nat.add_left_cancel ht

/-- Eliminate y from a bidegree. -/
def offset (p q d : ℕ) (r : Weight) : ℤ :=
  (d : ℤ) * (ofLex r).2 - (p : ℤ)*q * (ofLex r).1

theorem DegreePattern.offset_zero (h : DegreePattern p q d m n l)
    {i : Exponent} (he : timeWeight m n l i = 0) :
    offset p q d (weight (weights p q d) i) = 0 := by
  unfold timeWeight at he
  simp only [Nat.add_eq_zero_iff, Nat.mul_eq_zero, h.x_pos.ne', h.z_pos.ne',
    h.t_pos.ne', or_false] at he
  rw [offset, weight_monomial, ofLex_toLex, he.1.1, he.1.2, he.2]
  simp
  ring

/-- The last nonzero derivatives of x and z cannot both have the weight of
a power of y. -/
theorem DegreePattern.incompatible (h : DegreePattern p q d m n l) {s : Weight}
    (hx : offset p q d (weights p q d 0 + m • s) = 0)
    (hz : offset p q d (weights p q d 2 + n • s) = 0) : False := by
  have hq : q ≠ 0 := by intro e; have := h.growth; rw [e, zero_mul] at this; omega
  have hne : (p : ℤ)*n - (d : ℤ)*m ≠ 0 := by
    apply sub_ne_zero.mpr
    exact_mod_cast (show p*n ≠ d*m by rw [h.same]; exact h.growth.ne')
  simp [offset, weights, nsmul_eq_mul] at hx hz
  have he : ((p : ℤ)*n - (d : ℤ)*m) * q = 0 := by
    linear_combination (n : ℤ) * hx - (m : ℤ) * hz
  exact mul_ne_zero hne (Nat.cast_ne_zero.mpr hq) he

end KorasRussell.Bases
