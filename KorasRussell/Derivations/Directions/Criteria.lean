module

public import Mathlib.Tactic.LinearCombination
public import KorasRussell.Derivations.Directions.BaseChange

/-! Elementary tests for a direction at a vector field with the first variable as slice. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R : Type*} [CommRing R] {D : VectorField R} {v : Fin 4 → R}

/-- The minor containing x, with an overall change of sign. -/
def cross (D : VectorField R) (v : Fin 4 → R) (i j : Fin 4) : Space R :=
  (C (v i) - C (v 0) * D (X i)) * direction v (D (X j)) -
    (C (v j) - C (v 0) * D (X j)) * direction v (D (X i))

theorem Satisfies.cross_zero (h : Satisfies D v) (hs : D (X 0) = 1) (i j : Fin 4) :
    cross D v i j = 0 := by
  have hh := h 0 i j
  simp [minor, Matrix.det_fin_three, hs, Derivation.commutator_apply, derivation_C] at hh
  unfold cross
  linear_combination -hh

theorem Satisfies.specialize (h : Satisfies D v) (hs : D (X 0) = 1) (i j : Fin 4)
    (x y z w : R) : eval ![x,y,z,w] (cross D v i j) = 0 := by
  rw [h.cross_zero hs, map_zero]

theorem satisfies_of_distinct_products
    (h : ∀ i j : Fin 4, i ≠ j → C (v i) * direction v (D (X j)) = 0) :
    Satisfies D v := by
  have hp (i j : Fin 4) : C (v i) * direction v (D (X j)) =
      C (v j) * direction v (D (X i)) := by
    by_cases he : i = j
    · rw [he]
    rw [h i j he, h j i (Ne.symm he)]
  intro i j l
  simp [minor, Matrix.det_fin_three, Derivation.commutator_apply, derivation_C]
  linear_combination -D (X i) * hp j l + D (X j) * hp i l - D (X l) * hp i j

theorem cancel₂ {a : R} (h : IsUnit (2 : R)) (ha : 2*a = 0) : a = 0 :=
  h.mul_left_cancel (ha.trans (mul_zero _).symm)

theorem cancel₄ {a : R} (h : IsUnit (2 : R)) (ha : 4*a = 0) : a = 0 := by
  apply cancel₂ h
  apply cancel₂ h
  linear_combination ha

theorem cancel₈ {a : R} (h : IsUnit (2 : R)) (ha : 8*a = 0) : a = 0 := by
  apply cancel₂ h
  apply cancel₄ h
  linear_combination ha

theorem cancel₁₆ {a : R} (h : IsUnit (2 : R)) (ha : 16*a = 0) : a = 0 := by
  apply cancel₄ h
  apply cancel₄ h
  linear_combination ha

theorem cancel₃₂ {a : R} (h : IsUnit (2 : R)) (ha : 32*a = 0) : a = 0 := by
  apply cancel₁₆ h
  apply cancel₂ h
  linear_combination ha

end KorasRussell.LND.Directions
