module

public import KorasRussell.Cylinders.Bases.Coordinates
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# The obstruction for an affine expression with unit slope

Specializing a coordinate to zero produces a polynomial algebra. For an
affine expression with unit slope, this specialization instead recovers
the original coefficient algebra.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell
namespace Cylinders

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
variable [Algebra k A] [Algebra k B]

private def atPoint (k : Type*) [CommRing k] [Algebra k A] (a : A) : A[X] →ₐ[k] A :=
  aevalTower (AlgHom.id k A) a

private theorem atPoint_C (a b : A) : atPoint k a (C b) = b := aevalTower_C _ _ _
private theorem atPoint_X (a : A) : atPoint k a X = a := aevalTower_X _ _

private theorem recompute (a : A) (f : A[X] →ₐ[k] B) (hf : f X = f (C a)) (P : A[X]) :
    f (C (atPoint k a P)) = f P := by
  induction P using Polynomial.induction_on with
  | C c => rw [atPoint_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, map_mul, map_mul, ih, atPoint_X, map_mul f _ X, hf]

/-- An equivalence taking f+gX to the target variable induces an equivalence
on the coefficient algebras when g is a unit. -/
theorem remove_unit_slope (φ : A[X] ≃ₐ[k] B[X]) {f g : A} (hg : IsUnit g)
    (hφ : φ (C f + X * C g) = X) : Nonempty (A ≃ₐ[k] B) := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hg
  let a := -(f*v)
  have he : f + a*g = 0 := by
    dsimp only [a]
    rw [neg_mul, mul_assoc, mul_comm v, hv, mul_one, add_neg_cancel]
  let F := (atPoint k (0 : B)).comp φ.toAlgHom
  let G := (atPoint k a).comp φ.symm.toAlgHom
  have hF : F X = F (C a) := by
    have hu : F (C f + X * C g) = 0 := by
      change atPoint k 0 (φ _) = 0
      rw [hφ, atPoint_X]
    have hw := congrArg (fun r => F (C r)) he
    simp only [map_add, map_mul, map_zero] at hu hw
    apply (hg.map C |>.map F).isRegular.right
    exact add_left_cancel (hu.trans hw.symm)
  have hG : G X = G (C 0) := by
    rw [map_zero, map_zero]
    change atPoint k a (φ.symm X) = 0
    rw [← hφ, AlgEquiv.symm_apply_apply, map_add, map_mul, atPoint_C, atPoint_C, atPoint_X]
    exact he
  let U := F.comp (CAlgHom (R := k) (A := A))
  let V := G.comp (CAlgHom (R := k) (A := B))
  refine ⟨AlgEquiv.ofAlgHom U V ?_ ?_⟩
  · apply AlgHom.ext
    intro b
    change F (C (atPoint k a (φ.symm (C b)))) = b
    rw [recompute a F hF]
    change atPoint k 0 (φ (φ.symm (C b))) = b
    rw [AlgEquiv.apply_symm_apply, atPoint_C]
  · apply AlgHom.ext
    intro r
    change G (C (atPoint k 0 (φ (C r)))) = r
    rw [recompute (0 : B) G hG]
    change atPoint k a (φ.symm (φ (C r))) = r
    rw [AlgEquiv.symm_apply_apply, atPoint_C]

end Cylinders

/-- An expression f+gs with unit coefficient g cannot be a coordinate in
a polynomial coordinate system of the original one-variable cylinder. -/
theorem unitSlopeNotCoordinate (k : Type*) [Field k] [CharZero k] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (f g : KR k p q d) (hg : IsUnit g) :
    ¬ ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k,
      φ (C f + X * C g) = MvPolynomial.X 0 := by
  rintro ⟨φ, hφ⟩
  apply kr_notPolynomial k p q d hp hq hc hd (Fin 3)
  exact Cylinders.remove_unit_slope (φ.trans (MvPolynomial.finSuccEquiv k 3))
    (f := f) hg (by rw [AlgEquiv.trans_apply, hφ, MvPolynomial.finSuccEquiv_X_zero])

end KorasRussell
