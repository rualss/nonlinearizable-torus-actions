module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental

/-!
# Faithful flatness over a parameter with nonempty fibres

The parameter subalgebra is a principal ideal domain. The absence of
empty scalar fibres guarantees that its proper ideals stay proper.
We also record a pointwise nilpotence test on finite type algebras.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

section Faithfulness

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

private theorem faithful_of_reflects_units [IsPrincipalIdealRing R] [Module.Flat R S]
    (h : ∀ a : R, IsUnit (algebraMap R S a) → IsUnit a) :
    Module.FaithfullyFlat R S := by
  apply (Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top R S).mpr
  refine ⟨inferInstance, ?_⟩
  intro I hI
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hI
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  change I = Ideal.span {a} at ha
  rw [ha, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_eq_top] at hI
  exact ha.trans (Ideal.span_singleton_eq_top.mpr (h a hI))

variable {k : Type*} [Field k] [IsAlgClosed k] [IsDomain S] [Algebra k S]

private theorem parameter_unit {b : S}
    (hu : ∀ α : k, ¬ IsUnit (b - algebraMap k S α)) {P : k[X]}
    (hP : IsUnit (aeval b P)) : IsUnit P := by
  by_contra hn
  have hp : P ≠ 0 := by
    intro he
    rw [he, map_zero] at hP
    exact hP.ne_zero rfl
  obtain ⟨f, hf, hd⟩ := WfDvdMonoid.exists_irreducible_factor hn hp
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f (degree_pos_of_irreducible hf).ne'
  have he := _root_.map_dvd (aeval b) ((dvd_iff_isRoot.mpr hα).trans hd)
  rw [map_sub, aeval_X, aeval_C] at he
  exact hu α (isUnit_of_dvd_unit he hP)

theorem parameter_faithfully_flat {b : S} (hb : Transcendental k b)
    (hu : ∀ α : k, ¬ IsUnit (b - algebraMap k S α)) :
    Module.FaithfullyFlat (Algebra.adjoin k {b}) S := by
  let e := algEquivOfTranscendental k b hb
  have : IsPrincipalIdealRing (Algebra.adjoin k {b}) :=
    IsPrincipalIdealRing.of_surjective e e.surjective
  apply faithful_of_reflects_units
  intro c hc
  obtain ⟨P, rfl⟩ := e.surjective c
  apply (MulEquiv.isUnit_map e).mpr
  apply parameter_unit hu
  change IsUnit ((algEquivOfTranscendental k b hb P).val) at hc
  rwa [algEquivOfTranscendental_apply, ← Algebra.adjoin_aeval_self] at hc

end Faithfulness

/-- On an affine algebra over an algebraically closed field, vanishing on
all scalar points implies nilpotence. The algebra need not be reduced. -/
theorem nilpotent_of_points {k Z : Type*} [Field k] [IsAlgClosed k] [CommRing Z]
    [Algebra k Z] [Algebra.FiniteType k Z] {a : Z} (h : ∀ ψ : Z →ₐ[k] k, ψ a = 0) :
    IsNilpotent a := by
  have : IsJacobsonRing Z := isJacobsonRing_of_finiteType (A := k) (B := Z)
  change a ∈ (⊥ : Ideal Z).radical
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro I ⟨_, hI⟩
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (Z ⧸ I)
  let ψ : (Z ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply ψ.injective
  exact (h (ψ.comp (Ideal.Quotient.mkₐ k I))).trans (map_zero _).symm

end KorasRussell.Cylinders.Linear
