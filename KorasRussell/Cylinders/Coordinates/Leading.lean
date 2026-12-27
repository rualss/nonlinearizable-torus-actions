module

public import KorasRussell.Cylinders.Separated.HighestCoefficient
public import KorasRussell.Cylinders.Linear.AxisObstruction

/-!
# Leading coefficients of coordinates in the original cylinder variable

Given a system of polynomial coordinates, one of two independent
partial derivatives must move the original coefficient ring.
Its highest homogeneous part gives a nonzero locally nilpotent derivation
of the base preserving the leading coefficients of both common invariants
and individual coordinates.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell

universe u

namespace Cylinders.Coordinates

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {φ : A[X] ≃ₐ[k] MvPolynomial (Fin 4) k}

private theorem vertical (D : Derivation k A[X] A[X]) (h : ∀ t, D (C t) = 0)
    (F : A[X]) : D F = derivative F * D X := by
  induction F using Polynomial.induction_on with
  | C c => rw [h, derivative_C, zero_mul]
  | add f g hf hg => rw [map_add, derivative_add, hf, hg, add_mul]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, D.leibniz, derivative_mul, derivative_X, ih,
      smul_eq_mul, smul_eq_mul]
    ring

theorem moving {F : A[X]} (h : φ F = MvPolynomial.X 0) :
    ∃ D : Derivation k A[X] A[X], LND.LocallyNilpotent D ∧ (∃ t, D (C t) ≠ 0) ∧ D F = 0 := by
  obtain ⟨D,hD,h₁⟩ := Bases.pullback_lnd φ (Bases.partial_nilpotent k (1 : Fin 4))
  obtain ⟨E,hE,h₂⟩ := Bases.pullback_lnd φ (Bases.partial_nilpotent k (2 : Fin 4))
  by_cases hd : ∃ t, D (C t) ≠ 0
  · exact ⟨D,hD,hd,φ.injective (by rw [h₁ _, h, MvPolynomial.pderiv_X_of_ne (by decide), map_zero])⟩
  by_cases he : ∃ t, E (C t) ≠ 0
  · exact ⟨E,hE,he,φ.injective (by rw [h₂ _, h, MvPolynomial.pderiv_X_of_ne (by decide), map_zero])⟩
  push Not at hd he
  let G := φ.symm (MvPolynomial.X 1)
  let H := φ.symm (MvPolynomial.X 2)
  have hg : φ G = MvPolynomial.X 1 := φ.apply_symm_apply _
  have hh : φ H = MvPolynomial.X 2 := φ.apply_symm_apply _
  have hdg : D G = 1 := φ.injective (by rw [h₁ _, hg, MvPolynomial.pderiv_X_self, map_one])
  have heg : E G = 0 :=
    φ.injective (by rw [h₂ _, hg, MvPolynomial.pderiv_X_of_ne (by decide), map_zero])
  have heh : E H = 1 := φ.injective (by rw [h₂ _, hh, MvPolynomial.pderiv_X_self, map_one])
  have hc : D G * E X = E G * D X := by
    rw [vertical D hd G, vertical E he G, mul_right_comm]
  rw [hdg, heg, one_mul, zero_mul] at hc
  rw [vertical E he H, hc, mul_zero] at heh
  exact (zero_ne_one ((map_zero φ).symm.trans ((congrArg φ heh).trans (map_one φ)))).elim

end Cylinders.Coordinates

/-- A necessary condition for a polynomial coordinate on the cylinder,
with the degree taken in the original added variable. -/
theorem coordinateLeading (k A : Type u) [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A]
    (φ : Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k)
    (F : Polynomial A) (h : φ F = MvPolynomial.X 0) :
    ∃ δ : Derivation k A A, δ ≠ 0 ∧ LND.LocallyNilpotent δ ∧ δ F.leadingCoeff = 0 := by
  obtain ⟨D,hn,hm,hf⟩ := Cylinders.Coordinates.moving h
  obtain ⟨δ,hδ,hne,he⟩ := Cylinders.Separated.leading_common hn hm
  exact ⟨δ,hne,hδ,he F hf⟩

end KorasRussell
