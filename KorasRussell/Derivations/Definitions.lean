module

public import Mathlib.Algebra.Algebra.Subalgebra.Tower
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-!
# Locally nilpotent derivations

The conventions are algebraic. A local nilpotence bound may depend on the element.
The kernel is a subalgebra, so the source of a slice evaluation map is a polynomial
ring over that subalgebra.
-/

noncomputable section

namespace KorasRussell.LND

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- Every element is annihilated by some iterate of the derivation. -/
def LocallyNilpotent (D : Derivation k B B) : Prop :=
  ∀ x : B, ∃ n : ℕ, D^[n] x = 0

/-- The subalgebra of elements annihilated by D. -/
def constants (D : Derivation k B B) : Subalgebra k B where
  carrier := {x | D x = 0}
  add_mem' {x y} hx hy := by
    change D (x + y) = 0
    rw [map_add, show D x = 0 from hx, show D y = 0 from hy, add_zero]
  mul_mem' {x y} hx hy := by
    change D (x * y) = 0
    rw [D.leibniz, show D x = 0 from hx, show D y = 0 from hy, smul_zero, smul_zero, add_zero]
  algebraMap_mem' := D.map_algebraMap

/-- The simultaneous kernel of two derivations, with no commutation hypothesis. -/
def common (D E : Derivation k B B) : Subalgebra k B := constants D ⊓ constants E

@[simp]
theorem mem_constants {D : Derivation k B B} {x : B} :
    x ∈ constants D ↔ D x = 0 := Iff.rfl

@[simp]
theorem mem_common {D E : Derivation k B B} {x : B} :
    x ∈ common D E ↔ D x = 0 ∧ E x = 0 := Iff.rfl

end KorasRussell.LND
