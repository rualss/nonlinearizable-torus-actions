module

public import KorasRussell.Cylinders.Slopes.LinearFibre
public import KorasRussell.Cylinders.Coordinates.BaseObstruction

/-!
# Restrictions on polynomials affine in the original cylinder variable

A polynomial coordinate b+sa must have a nonzero slope in k[x,z,t].
No translate of the constant term can lie in that same subalgebra.
For slopes divisible by x this obstruction persists modulo x.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Slopes

namespace KorasRussell

universe u

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
variable (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
variable (b a : KR k p q d)
variable (φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k)
variable (he : φ (C b + X*C a) = MvPolynomial.X 0)

include hp hq hc hd he

/-- The nonzero slope necessarily belongs to the Derksen algebra. -/
theorem coordinateSlope :
    a ≠ 0 ∧ a ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz,map_zero,mul_zero,add_zero] at he
    exact baseNotCoordinate k p q d hp hq hc hd b ⟨φ,he⟩
  exact ⟨ha,slope_in_base hp hq hc hd ha φ he⟩

/-- For slopes vanishing over the whole exceptional fibre the constant
term must depend on y even after reduction modulo x. -/
theorem coordinateResiduePole (ha : KR.x k p q d ∣ a)
    (t : KR k p q d) (ht : t ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d}) :
    ¬ KR.x k p q d ∣ b-t :=
  fun h => divisor_pole hp hq hc hd (coordinateSlope k p q d hp hq hc hd b a φ he).1
    φ he ha h ht

/-- No translation of the original cylinder variable can put the
constant term in the Derksen algebra. -/
theorem coordinateConstantPole (h : KR k p q d) :
    b+a*h ∉ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} := by
  intro hb
  obtain ⟨ψ,hψ⟩ := shift_coordinate φ he h
  have ha := (coordinateSlope k p q d hp hq hc hd b a φ he).1
  have hda := pole_slope hp hq hc hd ha ψ hψ hb
  exact coordinateResiduePole k p q d hp hq hc hd _ _ ψ hψ hda _ hb (by rw [sub_self]; exact dvd_zero _)

end KorasRussell
