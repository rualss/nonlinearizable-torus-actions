module

public import KorasRussell.CyclicCovers.Comparison

/-!
# Base change on a cylinder

Adjoining a root of `Q(u) - x` commutes with adjoining independent
variables. We identify the universal cover on the cylinder with the
explicit stabilized equation, including the marked functions.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

namespace Pullback

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (Q : K[X]) (x : B) (σ : Type*)

/-- Natural map on coefficients under adjoining variables. -/
def includeCoeff : Pullback Q x →ₐ[K] Pullback Q (MvPolynomial.C x : MvPolynomial σ B) :=
  lift Q x ((base Q _).comp (IsScalarTower.toAlgHom K B (MvPolynomial σ B)))
    (parameter Q _) (by exact rel Q (MvPolynomial.C x))

@[simp] theorem includeCoeff_base (b : B) :
    includeCoeff Q x σ (base Q x b) = base Q (MvPolynomial.C x : MvPolynomial σ B)
      (MvPolynomial.C b) := by
  exact lift_base Q x ((base Q _).comp (IsScalarTower.toAlgHom K B (MvPolynomial σ B)))
    (parameter Q _) (by exact rel Q (MvPolynomial.C x)) b

@[simp] theorem includeCoeff_param :
    includeCoeff Q x σ (parameter Q x) =
      parameter Q (MvPolynomial.C x : MvPolynomial σ B) := by
  exact lift_parameter Q x ((base Q _).comp (IsScalarTower.toAlgHom K B (MvPolynomial σ B)))
    (parameter Q _) (by exact rel Q (MvPolynomial.C x))

/-- Extend a map on the coefficients and keep the new variables. -/
def forward : MvPolynomial σ (Pullback Q x) →ₐ[K]
    Pullback Q (MvPolynomial.C x : MvPolynomial σ B) :=
  extend (includeCoeff Q x σ) (fun j => base Q _ (MvPolynomial.X j))

/-- Map the root and all old and new variables back to their namesakes. -/
def backward : Pullback Q (MvPolynomial.C x : MvPolynomial σ B) →ₐ[K]
    MvPolynomial σ (Pullback Q x) :=
  let c := IsScalarTower.toAlgHom K (Pullback Q x) (MvPolynomial σ (Pullback Q x))
  lift Q _ (extend (c.comp (base Q x)) MvPolynomial.X) (c (parameter Q x))
    (by rw [aeval_algHom_apply, rel, extend_C]; rfl)

theorem left_inv :
    (backward Q x σ).comp (forward Q x σ) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext'
  · apply hom_ext
    · ext b
      simp [MvPolynomial.algebraMap_eq,
        forward, backward]
    · simp [MvPolynomial.algebraMap_eq,
        forward, backward]
  · intro j
    simp [forward, backward]

theorem right_inv :
    (forward Q x σ).comp (backward Q x σ) = AlgHom.id K _ := by
  apply hom_ext
  · apply MvPolynomial.algHom_ext'
    · ext b
      simp [MvPolynomial.algebraMap_eq,
        forward, backward]
    · intro j
      simp [forward, backward]
  · simp [MvPolynomial.algebraMap_eq,
      forward, backward]

/-- Polynomial base change commutes with a polynomial extension. -/
def cylinderEquiv : MvPolynomial σ (Pullback Q x) ≃ₐ[K]
    Pullback Q (MvPolynomial.C x : MvPolynomial σ B) :=
  AlgEquiv.ofAlgHom (forward Q x σ) (backward Q x σ)
    (right_inv Q x σ) (left_inv Q x σ)

@[simp] theorem cylinderEquiv_parameter :
    cylinderEquiv Q x σ (MvPolynomial.C (parameter Q x)) =
      parameter Q (MvPolynomial.C x : MvPolynomial σ B) := by
  change forward Q x σ _ = _
  rw [forward, extend_C, includeCoeff_param]

@[simp] theorem cylinderEquiv_X (i : σ) :
    cylinderEquiv Q x σ (MvPolynomial.X i) =
      base Q (MvPolynomial.C x : MvPolynomial σ B) (MvPolynomial.X i) :=
  extend_X _ _ _

end Pullback

variable {K : Type*} [CommRing K] (p q d k : ℕ) (Q : K[X])

/-- The two presentations of the cover of a stabilized hypersurface. -/
def baseChangeEquiv : Stabilized p q d Q k ≃ₐ[K] Pullback Q (marked K p q d k) :=
  (MvPolynomial.mapAlgEquiv (Fin k) (comparison p q d Q)).trans
    (Pullback.cylinderEquiv Q (KR.x K p q d) (Fin k))

@[simp] theorem baseChangeEquiv_u :
    baseChangeEquiv p q d k Q (u p q d Q k) = Pullback.parameter Q (marked K p q d k) := by
  change baseChangeEquiv p q d k Q (MvPolynomial.C (Coordinate.param p q d Q)) = _
  unfold baseChangeEquiv marked
  rw [AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_C]
  exact (congrArg (fun r => Pullback.cylinderEquiv Q (KR.x K p q d) (Fin k) (MvPolynomial.C r))
    (comparison_param p q d Q)).trans (Pullback.cylinderEquiv_parameter _ _ _)

@[simp] theorem baseChangeEquiv_X (i : Fin k) :
    baseChangeEquiv p q d k Q (MvPolynomial.X i) =
      Pullback.base Q (marked K p q d k) (MvPolynomial.X i) := by
  unfold baseChangeEquiv marked
  rw [AlgEquiv.trans_apply, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_X]
  exact Pullback.cylinderEquiv_X _ _ _ i

theorem baseChange :
    ∃ e : Stabilized p q d Q k ≃ₐ[K] Pullback Q (marked K p q d k),
      e (u p q d Q k) = Pullback.parameter Q (marked K p q d k) ∧
      ∀ i : Fin k, e (MvPolynomial.X i) =
        Pullback.base Q (marked K p q d k) (MvPolynomial.X i) :=
  ⟨baseChangeEquiv p q d k Q, baseChangeEquiv_u p q d k Q, baseChangeEquiv_X p q d k Q⟩

end KorasRussell.PolynomialCover
