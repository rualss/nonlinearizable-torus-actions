module

public import KorasRussell.CyclicCovers.Intrinsic

/-! # The coefficient ring of a polynomial decomposition -/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

/-- The factor splitting property descends along a polynomial retraction. -/
theorem coefficient_decomposition (T : Type*) [CommRing T] [DecompositionMonoid T[X]] :
    DecompositionMonoid T := by
  constructor
  intro a b c h
  have hd := _root_.map_dvd (C : T →+* T[X]) h
  rw [map_mul] at hd
  obtain ⟨u, v, hu, hv, he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  refine ⟨eval 0 u, eval 0 v, ?_, ?_, ?_⟩
  · simpa using _root_.map_dvd (evalRingHom 0) hu
  · simpa using _root_.map_dvd (evalRingHom 0) hv
  · simpa using congrArg (eval 0) he

/-- The algebraic properties of the ground ring of any polynomial
decomposition follow from the corresponding properties of the cylinder. -/
theorem coefficient_properties {K T : Type*} [Field K] [IsAlgClosed K] [CommRing T] [Algebra K T]
    (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (e : Base K p q d k ≃ₐ[K] T[X]) :
    IsDomain T ∧ UniqueFactorizationMonoid T ∧ IsNoetherianRing T ∧
      ∀ a : T, IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K T c = a := by
  obtain ⟨hd', hf, hu, _⟩ := base_factoriality K p q d k hp hc hd
  have := Function.Injective.isDomain e.symm e.symm.injective
  have := Function.Injective.isDomain (C : T →+* T[X]) C_injective
  have := e.toMulEquiv.uniqueFactorizationMonoid hf
  have := isNoetherianRing_of_surjective _ _ e.toRingEquiv.toRingHom e.surjective
  have := isNoetherianRing_of_surjective _ _ (evalRingHom (0 : T)) (fun a ↦ ⟨C a, eval_C⟩)
  have := coefficient_decomposition T
  have : WfDvdMonoid T := IsNoetherianRing.wfDvdMonoid
  refine ⟨inferInstance, inferInstance, inferInstance, fun a ↦ ⟨fun h ↦ ?_, ?_⟩⟩
  · obtain ⟨c, hc, hca⟩ := (hu _).mp ((h.map C).map e.symm)
    have h' := congrArg e hca
    rw [e.commutes, e.apply_symm_apply, Polynomial.algebraMap_apply] at h'
    exact ⟨c, hc, C_injective h'⟩
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map _

end KorasRussell.PolynomialCover
