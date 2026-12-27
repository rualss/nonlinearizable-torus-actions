module

public import Mathlib.RingTheory.MvPolynomial.Localization

/-! Localizing a polynomial cylinder in an element of its coefficient algebra. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B] {σ : Type*}

section
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem cylinder_tower (k : Type*) [CommRing k] [Algebra k A] (σ : Type*) (a : A) :
    IsScalarTower k (MvPolynomial σ A) (MvPolynomial σ (Localization.Away a)) := by
  apply IsScalarTower.of_algebraMap_eq
  intro r
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply,
    MvPolynomial.algebraMap_def, MvPolynomial.map_C, ← IsScalarTower.algebraMap_apply]

/-- A cylinder equivalence carries over to the localizations whenever it
identifies the chosen denominators, even when it mixes the other coordinates. -/
theorem localizeCylinder (e : MvPolynomial σ A ≃ₐ[k] MvPolynomial σ B)
    (a : A) (b : B) (h : e (C a) = C b) :
    ∃ φ : MvPolynomial σ (Localization.Away a) ≃ₐ[k] MvPolynomial σ (Localization.Away b),
      ∀ (x : A) (y : B), e (C x) = C y →
      φ (C (algebraMap A _ x)) = C (algebraMap B _ y) := by
  have := cylinder_tower k σ a
  have := cylinder_tower k σ b
  let M := (Submonoid.powers a).map (C (σ := σ))
  let N := (Submonoid.powers b).map (C (σ := σ))
  have he : M.map e = N := by
    unfold M N
    rw [Submonoid.map_powers, Submonoid.map_powers, Submonoid.map_powers, h]
  refine ⟨IsLocalization.algEquivOfAlgEquiv _ _ e he, fun x y hxy => ?_⟩
  have hh := IsLocalization.algEquivOfAlgEquiv_eq
    (S := MvPolynomial σ (Localization.Away a))
    (Q := MvPolynomial σ (Localization.Away b)) he (C x)
  rwa [MvPolynomial.algebraMap_def, MvPolynomial.algebraMap_def,
    MvPolynomial.map_C, hxy, MvPolynomial.map_C] at hh

end

theorem transport_denominator (e : MvPolynomial σ A ≃ₐ[k] MvPolynomial σ B)
    (F : Polynomial k) {a b : A} {c d : B} (ha : e (C a) = C c) (hb : e (C b) = C d) :
    e (C (Polynomial.aeval a F * b)) = C (Polynomial.aeval c F * d) := by
  let f := IsScalarTower.toAlgHom k A (MvPolynomial σ A)
  let g := IsScalarTower.toAlgHom k B (MvPolynomial σ B)
  have he : e (C (Polynomial.aeval a F)) = C (Polynomial.aeval c F) := by
    change e (f (Polynomial.aeval a F)) = g (Polynomial.aeval c F)
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply,
      ← Polynomial.aeval_algHom_apply]
    exact congrArg (fun t => Polynomial.aeval t F) ha
  rw [map_mul, map_mul, map_mul, he, hb]

end KorasRussell.Relative
