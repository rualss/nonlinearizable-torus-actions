module

public import KorasRussell.Cylinders.Linear.SurfaceDependence
public import KorasRussell.Cylinders.Linear.FlatParameter

/-!
# Scalar residues of a function algebraic over the parameter

A nonzero leading coefficient of a polynomial relation is enough for the
relation to survive in a given fibre. On integral fibres over an algebraically
closed field the specialized function must be a scalar.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

section Projection

variable {R S U k : Type*} [CommRing R] [CommRing S] [CommRing U] [Field k]
variable [Algebra R S] [Algebra k S] [Algebra k U]

private theorem specialize_relation (π : S →ₐ[k] U) (φ : R →+* k)
    (hφ : ∀ r : R, π (algebraMap R S r) = algebraMap k U (φ r)) {P : R[X]} {g : S}
    (hP : aeval g P = 0) (h : π (algebraMap R S P.leadingCoeff) ≠ 0) :
    IsAlgebraic k (π g) := by
  refine ⟨P.map φ, ?_, ?_⟩
  · intro hn
    have hz := congrArg (fun Q : k[X] => Q.coeff P.natDegree) hn
    rw [coeff_map, coeff_natDegree, coeff_zero] at hz
    exact h (by rw [hφ, hz, map_zero])
  · have hc : (algebraMap k U).comp φ = π.toRingHom.comp (algebraMap R S) :=
      RingHom.ext fun r => (hφ r).symm
    rw [aeval_def, eval₂_map, hc, ← eval₂_map]
    change eval₂ π.toRingHom (π.toRingHom g) _ = _
    rw [eval₂_at_apply, eval_map]
    exact (congrArg π hP).trans (map_zero _)

end Projection

universe u
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {b g : S}

private theorem parameter_specialization (hb : Transcendental k b) (α : k)
    (r : Algebra.adjoin k {b}) :
    reduceAt k (b - algebraMap k S α) (algebraMap (Algebra.adjoin k {b}) S r) =
    algebraMap k _ (Algebra.adjoin.evalOfTranscendental b hb α r) := by
  let π := reduceAt k (b - algebraMap k S α)
  have he : π b = algebraMap k _ α := by
    rw [← π.commutes, ← sub_eq_zero, ← map_sub]
    exact reduceAt_zero.mpr (dvd_refl _)
  obtain ⟨P, rfl⟩ := (algEquivOfTranscendental k b hb).surjective r
  rw [algEquivOfTranscendental_apply, Algebra.adjoin.evalOfTranscendental_aeval,
    ← Algebra.adjoin_aeval_self]
  change π (aeval b P) = _
  rw [← aeval_algHom_apply, he, aeval_algebraMap_apply]

theorem scalar_residues [IsAlgClosed k] (hb : Transcendental k b)
    (hg : IsAlgebraic (Algebra.adjoin k {b}) g) :
    ∃ r : S, r ≠ 0 ∧ ∀ α : k, Prime (b - algebraMap k S α) →
      ¬ (b - algebraMap k S α) ∣ r → ∃ β : k, b - algebraMap k S α ∣ g - algebraMap k S β := by
  obtain ⟨P,hP,h⟩ := hg
  refine ⟨P.leadingCoeff.val, fun hz => (leadingCoeff_ne_zero.mpr hP) (Subtype.ext hz),
    fun α hp hr => ?_⟩
  let π := reduceAt k (b - algebraMap k S α)
  have : IsDomain (Surface (b - algebraMap k S α)) := surface_domain hp
  have ha := specialize_relation π (Algebra.adjoin.evalOfTranscendental b hb α).toRingHom
    (parameter_specialization hb α) h ((reduceAt_zero (k := k)).not.mpr hr)
  obtain ⟨β, hβ⟩ := scalar_of_algebraic ha
  refine ⟨β, (reduceAt_zero (k := k)).mp ?_⟩
  change π _ = _
  rw [map_sub, π.commutes, hβ, sub_self]

end KorasRussell.Cylinders.Linear
