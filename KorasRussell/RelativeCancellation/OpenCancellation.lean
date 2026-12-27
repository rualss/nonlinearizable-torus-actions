module

public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import KorasRussell.RelativeCancellation.Chart
public import KorasRussell.RelativeCancellation.Line
public import KorasRussell.RelativeCancellation.LocalizeCylinder

/-!
# Cancellation on the open part of the polynomial pair

After inverting F(u)v the pair gives a polynomial line over a factorial
base. This module transfers the given cylinder equivalence to the two
localizations, verifies that the entire base is fixed, and applies the
relative line cancellation theorem.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

universe u

/-- A cylinder of a polynomial line over R determines the line whenever
the comparison identifies the two marked structure maps. -/
theorem cancel_over_base {k R A : Type u} [CommRing k] [CommRing R] [CommRing A]
    [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]
    [Algebra k R] [Algebra k A] {σ : Type} [Fintype σ] (ρ : R →ₐ[k] A)
    (φ : MvPolynomial σ (Polynomial R) ≃ₐ[k] MvPolynomial σ A)
    (hφ : ∀ x : R, φ (C (Polynomial.C x)) = C (ρ x)) :
    ∃ e : Polynomial R ≃ₐ[k] A, ∀ x : R, e (Polynomial.C x) = ρ x := by
  let : Algebra R A := ρ.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq fun r => (ρ.commutes r).symm
  let ψ : MvPolynomial σ (Polynomial R) ≃ₐ[R] MvPolynomial σ A :=
    AlgEquiv.ofCommutes φ.toRingEquiv hφ
  let θ := ψ.symm.trans (optionEquivRight R σ).symm
  obtain ⟨e⟩ := cancelLineOfCard θ (by simp)
  exact ⟨e.restrictScalars k, fun x => e.commutes x⟩

namespace Model

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]

theorem denominator_nonzero (F : Polynomial k) (hF : F ≠ 0) : denominator F ≠ 0 := by
  have hu : 0 < (X (0 : Fin 2) : Plane k).totalDegree := by rw [totalDegree_X]; decide
  exact mul_ne_zero ((map_ne_zero_iff _ (nonconstant_injective hu)).mpr hF) (X_ne_zero _)

omit [CharZero k] in
theorem marks_determine_base (F : Polynomial k) (ρ : OpenBase F →ₐ[k] A)
    {σ : Type} (φ : MvPolynomial σ (Polynomial (OpenBase F)) ≃ₐ[k] MvPolynomial σ A)
    (h0 : φ (C (planeMap F (X 0))) = C (ρ (axisMap F (X 0))))
    (h1 : φ (C (planeMap F (X 1))) = C (ρ (axisMap F (X 1)))) :
    ∀ x : OpenBase F, φ (C (Polynomial.C x)) = C (ρ x) := by
  let f := (IsScalarTower.toAlgHom k (Polynomial (OpenBase F))
    (MvPolynomial σ (Polynomial (OpenBase F)))).comp Polynomial.CAlgHom
  let g := IsScalarTower.toAlgHom k A (MvPolynomial σ A)
  have he : φ.toAlgHom.comp f = g.comp ρ := plane_ext F h0 h1
  intro x
  exact DFunLike.congr_fun he x

theorem openCancellation (m : ℕ) (F : Polynomial k) (G : Plane k) (hF : F ≠ 0)
    (n : ℕ) (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
    (a b : A) (ha : e (C (u k m)) = C a) (hb : e (C (v m F G)) = C b) :
    ∃ φ : Polynomial (OpenBase F) ≃ₐ[k] Localization.Away (Polynomial.aeval a F * b),
      φ (Polynomial.C (algebraMap (Plane k) _ (X 0))) = algebraMap A _ a ∧
      φ (Polynomial.C (algebraMap (Plane k) _ (X 1))) = algebraMap A _ b := by
  let den := Polynomial.aeval a F * b
  let T := Localization.Away den
  let ι := IsScalarTower.toAlgHom k A T
  have hu : IsUnit (Polynomial.aeval (ι a) F * ι b) := by
    rw [Polynomial.aeval_algHom_apply, ← map_mul]
    exact IsLocalization.Away.algebraMap_isUnit den
  obtain ⟨ρ, hρ₀, hρ₁⟩ := lift_plane F _ _ hu
  obtain ⟨ψ, hψ⟩ := localizeCylinder e (speed m F G) den (transport_denominator e F ha hb)
  obtain ⟨θ, hθ₀, hθ₁, _⟩ := pairChart m F G
  let φ := (MvPolynomial.mapAlgEquiv (Fin n) θ).trans ψ
  have hc : ∀ x : OpenBase F, φ (C (Polynomial.C x)) = C (ρ x) := by
    apply marks_determine_base
    · change ψ (MvPolynomial.mapAlgEquiv (Fin n) θ
        (C (Polynomial.C (algebraMap (Plane k) _ (X 0))))) = _
      rw [mapAlgEquiv_apply, map_C, RingHom.coe_coe, hθ₀, hψ _ _ ha, hρ₀]
      rfl
    · change ψ (MvPolynomial.mapAlgEquiv (Fin n) θ
        (C (Polynomial.C (algebraMap (Plane k) _ (X 1))))) = _
      rw [mapAlgEquiv_apply, map_C, RingHom.coe_coe, hθ₁, hψ _ _ hb, hρ₁]
      rfl
  have : IsDomain (OpenBase F) :=
    IsLocalization.Away.isDomain _ (denominator_nonzero F hF)
  have : UniqueFactorizationMonoid (OpenBase F) :=
    UniqueFactorizationMonoid.of_isLocalization (.powers (denominator F)) _
  obtain ⟨χ,hχ⟩ := cancel_over_base ρ φ hc
  exact ⟨χ,(hχ _).trans hρ₀,(hχ _).trans hρ₁⟩

end Model
end KorasRussell.Relative
