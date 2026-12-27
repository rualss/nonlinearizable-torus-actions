module

public import KorasRussell.RelativeCancellation.PolynomialPair

/-!
# The open chart over the marked plane

Inverting F(u)v identifies the triple algebra with a polynomial algebra
in S over the localized plane. Both maps are obtained by universal
properties and checked on the actual generators.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Model

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (m : ℕ) (F : Polynomial k) (G : Plane k)

abbrev axisMap : Plane k →ₐ[k] OpenBase F :=
  IsScalarTower.toAlgHom k (Plane k) (OpenBase F)

abbrev planeMap : Plane k →ₐ[k] Polynomial (OpenBase F) :=
  Polynomial.CAlgHom.comp (axisMap F)

abbrev tripleMap : Three k →ₐ[k] OpenThree m F G :=
  IsScalarTower.toAlgHom k (Three k) (OpenThree m F G)

theorem lift_away {A : Type*} [CommRing A] [Algebra k A] {f : A}
    (φ : A →ₐ[k] R) (h : IsUnit (φ f)) :
    ∃ ψ : Localization.Away f →ₐ[k] R, ∀ a, ψ (algebraMap A _ a) = φ a := by
  refine ⟨IsLocalization.Away.liftAlgHom f h, fun a => ?_⟩
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  rfl

theorem lift_plane (a b : R) (h : IsUnit (Polynomial.aeval a F * b)) :
    ∃ φ : OpenBase F →ₐ[k] R, φ (axisMap F (X 0)) = a ∧ φ (axisMap F (X 1)) = b := by
  let ψ : Plane k →ₐ[k] R := aeval ![a,b]
  have h₀ : ψ (X 0) = a := aeval_X _ _
  have h₁ : ψ (X 1) = b := aeval_X _ _
  have hh : IsUnit (ψ (denominator F)) := by rwa [map_denominator, h₀, h₁]
  obtain ⟨φ,hφ⟩ := lift_away ψ hh
  exact ⟨φ, (hφ _).trans h₀, (hφ _).trans h₁⟩

theorem plane_ext {φ ψ : OpenBase F →ₐ[k] R}
    (ha : φ (axisMap F (X 0)) = ψ (axisMap F (X 0)))
    (hb : φ (axisMap F (X 1)) = ψ (axisMap F (X 1))) : φ = ψ := by
  apply IsLocalization.algHom_ext (.powers (denominator F))
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact ha
  · exact hb

theorem line_ext {φ ψ : Polynomial (OpenBase F) →ₐ[k] R}
    (ha : φ (planeMap F (X 0)) = ψ (planeMap F (X 0)))
    (hb : φ (planeMap F (X 1)) = ψ (planeMap F (X 1)))
    (ht : φ Polynomial.X = ψ Polynomial.X) : φ = ψ := by
  apply Polynomial.algHom_ext' _ ht
  exact plane_ext F ha hb

theorem chart_ext {φ ψ : OpenThree m F G →ₐ[k] R}
    (ha : φ (tripleMap m F G (u k m)) = ψ (tripleMap m F G (u k m)))
    (hb : φ (tripleMap m F G (v m F G)) = ψ (tripleMap m F G (v m F G)))
    (ht : φ (tripleMap m F G (s m F G)) = ψ (tripleMap m F G (s m F G))) : φ = ψ := by
  apply IsLocalization.algHom_ext (.powers (speed m F G))
  exact triple_ext m F G _ _
    ((IsLocalization.Away.algebraMap_isUnit (S := OpenThree m F G) (speed m F G)).map ψ)
    ha hb ht

theorem fromLine :
    ∃ φ : Polynomial (OpenBase F) →ₐ[k] OpenThree m F G,
      φ (planeMap F (X 0)) = tripleMap m F G (u k m) ∧
      φ (planeMap F (X 1)) = tripleMap m F G (v m F G) ∧
      φ Polynomial.X = tripleMap m F G (s m F G) := by
  let ρ := tripleMap m F G
  have hh : IsUnit (Polynomial.aeval (ρ (u k m)) F * ρ (v m F G)) := by
    rw [← map_speed]
    exact IsLocalization.Away.algebraMap_isUnit _
  obtain ⟨ψ,ha,hb⟩ := lift_plane F _ _ hh
  refine ⟨Polynomial.aevalTower ψ (ρ (s m F G)), ?_, ?_, Polynomial.aevalTower_X _ _⟩
  · exact (Polynomial.aevalTower_C _ _ _).trans ha
  · exact (Polynomial.aevalTower_C _ _ _).trans hb

theorem toLine :
    ∃ ψ : OpenThree m F G →ₐ[k] Polynomial (OpenBase F),
      ψ (tripleMap m F G (u k m)) = planeMap F (X 0) ∧
      ψ (tripleMap m F G (v m F G)) = planeMap F (X 1) ∧
      ψ (tripleMap m F G (s m F G)) = Polynomial.X := by
  have hh : IsUnit (Polynomial.aeval (planeMap F (X 0)) F * planeMap F (X 1)) := by
    rw [← map_denominator]
    exact (IsLocalization.Away.algebraMap_isUnit (S := OpenBase F) (denominator F)).map
      Polynomial.C
  obtain ⟨φ, ha, hb, ht⟩ := lift_triple m F G _ _ Polynomial.X hh
  have hu : IsUnit (φ (speed m F G)) := by rwa [map_speed, ha, hb]
  obtain ⟨ψ,hψ⟩ := lift_away φ hu
  exact ⟨ψ,(hψ _).trans ha,(hψ _).trans hb,(hψ _).trans ht⟩

theorem pairChart :
    ∃ e : Polynomial (OpenBase F) ≃ₐ[k] OpenThree m F G,
      e (Polynomial.C (algebraMap (Plane k) _ (X 0))) = algebraMap (Three k) _ (u k m) ∧
      e (Polynomial.C (algebraMap (Plane k) _ (X 1))) = algebraMap (Three k) _ (v m F G) ∧
      e Polynomial.X = algebraMap (Three k) _ (s m F G) := by
  obtain ⟨φ, ha, hb, ht⟩ := fromLine m F G
  obtain ⟨ψ, ha', hb', ht'⟩ := toLine m F G
  have h₁ : φ.comp ψ = AlgHom.id k _ := by
    apply chart_ext m F G
    · rw [AlgHom.comp_apply, ha', ha]; rfl
    · rw [AlgHom.comp_apply, hb', hb]; rfl
    · rw [AlgHom.comp_apply, ht', ht]; rfl
  have h₂ : ψ.comp φ = AlgHom.id k _ := by
    apply line_ext F
    · rw [AlgHom.comp_apply, ha, ha']; rfl
    · rw [AlgHom.comp_apply, hb, hb']; rfl
    · rw [AlgHom.comp_apply, ht, ht']; rfl
  exact ⟨AlgEquiv.ofAlgHom φ ψ h₁ h₂, ha, hb, ht⟩

end KorasRussell.Relative.Model
