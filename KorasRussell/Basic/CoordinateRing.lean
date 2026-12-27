module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.FinCases

/-!
# The Koras–Russell coordinate ring

The four indices are ordered as `x, y, z, t`. The presentation and its universal
property work over any commutative base, with no numerical restrictions.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell

variable (k : Type*) [CommRing k] (p q d : ℕ)

/-- The defining polynomial of the hypersurface. -/
def equation : MvPolynomial (Fin 4) k :=
  X 0 + X 0 ^ d * X 1 + X 2 ^ p + X 3 ^ q

/-- The coordinate ring of the hypersurface, given by its ordinary presentation. -/
abbrev KR := MvPolynomial (Fin 4) k ⧸ Ideal.span {equation k p q d}

namespace KR

/-- Projection from the polynomial algebra. -/
def proj : MvPolynomial (Fin 4) k →ₐ[k] KR k p q d :=
  Ideal.Quotient.mkₐ k _

def x := proj k p q d (X 0)
def y := proj k p q d (X 1)
def z := proj k p q d (X 2)
def t := proj k p q d (X 3)

theorem rel :
    x k p q d + x k p q d ^ d * y k p q d + z k p q d ^ p + t k p q d ^ q = 0 := by
  have h : proj k p q d (equation k p q d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  unfold x y z t
  simpa only [equation, map_add, map_mul, map_pow] using h

variable {R : Type*} [CommRing R] [Algebra k R]

/-- Evaluation at any solution of the equation. -/
def lift (a b c s : R) (h : a + a ^ d * b + c ^ p + s ^ q = 0) :
    KR k p q d →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval ![a, b, c, s]) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul]
    have he : aeval ![a, b, c, s] (equation k p q d) = 0 := by
      simp only [equation, map_add, map_mul, map_pow, aeval_X]
      exact h
    rw [he, zero_mul])

variable (a b c s : R) (h : a + a ^ d * b + c ^ p + s ^ q = 0)

@[simp] theorem lift_proj (f : MvPolynomial (Fin 4) k) :
    lift k p q d a b c s h (proj k p q d f) = aeval ![a, b, c, s] f := rfl

@[simp] theorem lift_x : lift k p q d a b c s h (x k p q d) = a :=
  aeval_X ![a, b, c, s] (0 : Fin 4)

@[simp] theorem lift_y : lift k p q d a b c s h (y k p q d) = b :=
  aeval_X ![a, b, c, s] (1 : Fin 4)

@[simp] theorem lift_z : lift k p q d a b c s h (z k p q d) = c :=
  aeval_X ![a, b, c, s] (2 : Fin 4)

@[simp] theorem lift_t : lift k p q d a b c s h (t k p q d) = s :=
  aeval_X ![a, b, c, s] (3 : Fin 4)

variable {k p q d}

theorem hom_ext {f g : KR k p q d →ₐ[k] R}
    (hx : f (x k p q d) = g (x k p q d)) (hy : f (y k p q d) = g (y k p q d))
    (hz : f (z k p q d) = g (z k p q d)) (ht : f (t k p q d) = g (t k p q d)) :
    f = g := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact ht

end KR
end KorasRussell
