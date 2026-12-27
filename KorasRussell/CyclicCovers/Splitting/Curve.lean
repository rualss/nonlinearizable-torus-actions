module

public import KorasRussell.CyclicCovers.Splitting.Definitions
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Universal property and base change of a separated polynomial curve -/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace KorasRussell.PolynomialCover.Splitting

variable {L R : Type*} [CommRing L] [CommRing R] [Algebra L R]

/-- The curve with coordinates `w,u` satisfying `Q(u)=g(w)`. -/
abbrev Curve (Q g : L[X]) := AdjoinRoot (relation Q g)

namespace Curve

variable (Q g : L[X])

def w : Curve Q g := AdjoinRoot.of _ X
def u : Curve Q g := AdjoinRoot.root _

theorem aeval_w (p : L[X]) : aeval (w Q g) p = AdjoinRoot.of (relation Q g) p := by
  have he : aeval (w Q g) = AdjoinRoot.ofAlgHom L (relation Q g) :=
    Polynomial.algHom_ext (aeval_X _)
  rw [he]
  rfl

theorem aeval_u (p : L[X]) : aeval (u Q g) p = AdjoinRoot.mk (relation Q g) (p.map C) :=
  AdjoinRoot.aeval_eq_of_algebra _ _

theorem eq : aeval (u Q g) Q = aeval (w Q g) g := by
  rw [aeval_u, aeval_w]
  exact AdjoinRoot.mk_eq_mk.mpr (dvd_refl _)

variable (x y : R) (h : aeval y Q = aeval x g)

/-- Evaluation at a solution of the equation. -/
def lift : Curve Q g →ₐ[L] R :=
  AdjoinRoot.liftAlgHom _ (aeval x) y (by
    rw [relation, eval₂_sub, eval₂_C, eval₂_map, sub_eq_zero]
    have hc : (aeval x).toRingHom.comp C = algebraMap L R := RingHom.ext fun c ↦ aeval_C x c
    rw [AlgHom.toRingHom_eq_coe] at hc
    rw [hc]
    exact h)

@[simp] theorem lift_w : lift Q g x y h (w Q g) = x := by
  rw [lift, w, AdjoinRoot.liftAlgHom_of, aeval_X]

@[simp] theorem lift_u : lift Q g x y h (u Q g) = y :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem hom_ext {f g' : Curve Q g →ₐ[L] R}
    (hw : f (w Q g) = g' (w Q g)) (hu : f (u Q g) = g' (u Q g)) : f = g' :=
  AdjoinRoot.algHom_ext' (Polynomial.algHom_ext hw) hu

section Tensor

variable (E : Type*) [CommRing E] [Algebra L E]

local notation "Qₑ" => Q.map (algebraMap L E)
local notation "gₑ" => g.map (algebraMap L E)

/-- Change of coefficients on the two generators. -/
def change : Curve Q g →ₐ[L] Curve Qₑ gₑ :=
  lift Q g (w Qₑ gₑ) (u Qₑ gₑ) (by
    rw [← aeval_map_algebraMap E _ Q, ← aeval_map_algebraMap E _ g, eq])

def fromTensor : E ⊗[L] Curve Q g →ₐ[E] Curve Qₑ gₑ :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) (change Q g E) (fun _ _ ↦ Commute.all _ _)

def toTensor : Curve Qₑ gₑ →ₐ[E] E ⊗[L] Curve Q g :=
  let i : Curve Q g →ₐ[L] E ⊗[L] Curve Q g := Algebra.TensorProduct.includeRight
  lift Qₑ gₑ (i (w Q g)) (i (u Q g)) (by
    rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_algHom_apply, aeval_algHom_apply, eq])

@[simp] theorem fromTensor_right (a : Curve Q g) :
    fromTensor Q g E (1 ⊗ₜ[L] a) = change Q g E a := by
  rw [fromTensor, Algebra.TensorProduct.lift_tmul, map_one, one_mul]

@[simp] theorem toTensor_w : toTensor Q g E (w Qₑ gₑ) = 1 ⊗ₜ[L] w Q g := by
  rw [toTensor, lift_w]
  rfl

@[simp] theorem toTensor_u : toTensor Q g E (u Qₑ gₑ) = 1 ⊗ₜ[L] u Q g := by
  rw [toTensor, lift_u]
  rfl

/-- Extending scalars agrees with changing the coefficients of both polynomials. -/
def tensorEquiv : E ⊗[L] Curve Q g ≃ₐ[E] Curve Qₑ gₑ :=
  AlgEquiv.ofAlgHom (fromTensor Q g E) (toTensor Q g E)
    (by apply hom_ext <;> simp [change])
    (by
      apply Algebra.TensorProduct.ext
      · exact Subsingleton.elim _ _
      · apply hom_ext
        · change toTensor Q g E (fromTensor Q g E (1 ⊗ₜ[L] w Q g)) = 1 ⊗ₜ[L] w Q g
          rw [fromTensor_right, change, lift_w, toTensor_w]
        · change toTensor Q g E (fromTensor Q g E (1 ⊗ₜ[L] u Q g)) = 1 ⊗ₜ[L] u Q g
          rw [fromTensor_right, change, lift_u, toTensor_u])

end Tensor
end Curve
end KorasRussell.PolynomialCover.Splitting
