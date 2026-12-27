module

public import KorasRussell.CyclicCovers.Maps

/-!
# Comparison with the ordinary Koras–Russell quotient

Both maps are constructed by evaluation on generators. In one direction
`x` is sent to `Q(u)`, and in the other the defining equation is recovered
from the relation `Q(u) = x`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K : Type*} [CommRing K] (p q d : ℕ) (Q : K[X])

open Coordinate

/-- Substitution `x ↦ Q(u)` on the original hypersurface. -/
def substitution : KR K p q d →ₐ[K] Coordinate p q d Q :=
  KR.lift K p q d (aeval (param p q d Q) Q) (y p q d Q) (z p q d Q) (t p q d Q)
    (Coordinate.rel p q d Q)

/-- For `Q = X` the new presentation is just a change of variable order. -/
def specialization (K : Type*) [CommRing K] (p q d : ℕ) :
    KR K p q d ≃ₐ[K] Coordinate p q d (X : K[X]) :=
  AlgEquiv.ofAlgHom (substitution p q d X)
    (Coordinate.lift p q d X (KR.x K p q d) (KR.y K p q d) (KR.z K p q d)
      (KR.t K p q d) (by rw [aeval_X]; exact KR.rel K p q d))
    (by apply Coordinate.hom_ext <;> simp [substitution])
    (by apply KR.hom_ext <;> simp [substitution])

@[simp] theorem specialization_x (K : Type*) [CommRing K] (p q d : ℕ) :
    specialization K p q d (KR.x K p q d) = param p q d X :=
  (KR.lift_x K p q d _ _ _ _ (Coordinate.rel p q d X)).trans (aeval_X _)

/-- The map from the polynomial base change, with no free variables. -/
def fromPullback : Pullback Q (KR.x K p q d) →ₐ[K] Coordinate p q d Q :=
  Pullback.lift Q _ (substitution p q d Q) (param p q d Q)
    (KR.lift_x K p q d _ _ _ _ (Coordinate.rel p q d Q)).symm

/-- The inverse sends the coordinate `u` to the root of `Q(u)-x`. -/
def toPullback : Coordinate p q d Q →ₐ[K] Pullback Q (KR.x K p q d) :=
  let f := Pullback.base Q (KR.x K p q d)
  Coordinate.lift p q d Q (Pullback.parameter Q (KR.x K p q d))
    (f (KR.y K p q d)) (f (KR.z K p q d)) (f (KR.t K p q d)) (by
      rw [Pullback.rel]
      simpa only [map_add, map_mul, map_pow, map_zero] using
        congrArg f (KR.rel K p q d))

/-- The polynomial cover is the principal quotient on the original
hypersurface with the root `u` adjoined. -/
def comparison : Coordinate p q d Q ≃ₐ[K] Pullback Q (KR.x K p q d) :=
  AlgEquiv.ofAlgHom (toPullback p q d Q) (fromPullback p q d Q)
    (by
      apply Pullback.hom_ext
      · apply KR.hom_ext <;>
          simp [fromPullback, toPullback, substitution, ← aeval_algHom_apply, Pullback.rel]
      · simp [fromPullback, toPullback, substitution])
    (by
      apply Coordinate.hom_ext <;>
        simp [fromPullback, toPullback, substitution])

@[simp] theorem comparison_param :
    comparison p q d Q (param p q d Q) = Pullback.parameter Q (KR.x K p q d) := by
  change toPullback p q d Q (param p q d Q) = _
  simp [toPullback]

end KorasRussell.PolynomialCover
