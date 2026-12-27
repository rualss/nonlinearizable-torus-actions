module

public import KorasRussell.CyclicCovers.Factorial
public import Mathlib.RingTheory.MvPolynomial.Localization

/-! # The polynomial chart of a stabilized cover -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Localization commutes with adjoining arbitrary independent variables. -/
def mvLocalization (K σ : Type*) {R : Type*} [CommRing K] [CommRing R] [Algebra K R] (a : R) :
    Localization.Away (MvPolynomial.C a : MvPolynomial σ R) ≃ₐ[K]
      MvPolynomial σ (Localization.Away a) := by
  have : IsScalarTower K (MvPolynomial σ R) (MvPolynomial σ (Localization.Away a)) := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_def,
      MvPolynomial.algebraMap_apply, MvPolynomial.map_C]
    rfl
  have h : IsLocalization.Away (MvPolynomial.C a : MvPolynomial σ R)
      (MvPolynomial σ (Localization.Away a)) := by
    unfold IsLocalization.Away
    rw [← Submonoid.map_powers]
    exact MvPolynomial.isLocalization _ _
  exact (IsLocalization.algEquiv (Submonoid.powers (MvPolynomial.C a : MvPolynomial σ R))
    (Localization.Away _) (MvPolynomial σ (Localization.Away a))).restrictScalars K

/-- For every finite extension by independent variables, the complement
of `Q=0` is polynomial in `z,t,s₁,…,sₖ` over `K[u,1/Q]`. -/
def stabilizedLocalizationEquiv {K : Type*} [Field K] (p q d k : ℕ)
    {Q : K[X]} (hQ : Q ≠ 0) :
    Localization.Away (MvPolynomial.C (axis p q d Q Q) : Stabilized p q d Q k) ≃ₐ[K]
      MvPolynomial (Fin k) (MvPolynomial (Fin 2) (Localization.Away Q)) :=
  (mvLocalization K (Fin k) (axis p q d Q Q)).trans <|
    MvPolynomial.mapAlgEquiv (Fin k)
      (((localizationEquiv p q d hQ).restrictScalars K).trans (mvLocalization K (Fin 2) Q))

end KorasRussell.PolynomialCover
