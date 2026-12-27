module

public import KorasRussell.Cylinders.Coordinates.KernelLine
public import KorasRussell.Cylinders.Bases.Axis
public import KorasRussell.Cylinders.Transcendence

/-!
# Kernels on the threefold are polynomial planes over the marked axis

The invariant subalgebra lies in the Derksen algebra and contains x.
In that polynomial chart the relative line argument applies to the
entire kernel.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.LND
open KorasRussell.PolynomialCover

namespace KorasRussell

universe u

namespace Cylinders.Coordinates

variable (k : Type u) [Field k] (p q d : ℕ)

def axisMap : Axes k →ₐ[k] KR k p q d :=
  (specialization k p q d).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom k (Axes k) (Coordinate p q d X))

theorem axisMap_injective : Function.Injective (axisMap k p q d) :=
  (specialization k p q d).symm.injective.comp (inclusion_injective p q d X_ne_zero)

theorem axisMap_C (P : k[X]) :
    axisMap k p q d (MvPolynomial.C P) = aeval (KR.x k p q d) P := by
  apply (specialization k p q d).injective
  rw [axisMap, AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply,
    ← aeval_algHom_apply,specialization_x,Coordinate.eval_param]
  rfl

theorem base_range :
    Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} ≤
      (axisMap k p q d).range := by
  apply Algebra.adjoin_le
  intro t ht
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨MvPolynomial.C X,(axisMap_C k p q d X).trans (aeval_X _)⟩
  · refine ⟨MvPolynomial.X 0,?_⟩
    change (specialization k p q d).symm _ = _
    rw [AlgEquiv.symm_apply_eq]
    exact (KR.lift_z k p q d _ _ _ _ (Coordinate.rel p q d X)).symm
  · refine ⟨MvPolynomial.X 1,?_⟩
    change (specialization k p q d).symm _ = _
    rw [AlgEquiv.symm_apply_eq]
    exact (KR.lift_t k p q d _ _ _ _ (Coordinate.rel p q d X)).symm

end Cylinders.Coordinates

open Cylinders.Coordinates

/-- For every nonzero locally nilpotent derivation of the threefold,
the kernel has two free generators with x as the first one. -/
theorem kernelAxis (k : Type u) [Field k] [CharZero k]
    (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (D : Derivation k (KR k p q d) (KR k p q d)) (hn : LocallyNilpotent D) (hne : D ≠ 0) :
    ∃ e : k[X][X] ≃ₐ[k] ↥(constants D), (e (C X)).val = KR.x k p q d := by
  have : IsDomain (KR k p q d) := Bases.base_domain (by omega) (by omega)
  apply kernel_line (kr_trdeg k p q d (by omega)) _ (axisMap_injective k p q d)
    (axisMap_C k p q d) (kr_lnd_x k p q d hp hq hc hd D hn) hn hne
  intro f hf
  exact base_range k p q d (Bases.invariant_of_nonzero hp hq hc hd hne hn hf).mem_adjoin

end KorasRussell
