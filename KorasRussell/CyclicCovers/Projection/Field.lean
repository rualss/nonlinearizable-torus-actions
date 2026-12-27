module

public import KorasRussell.CyclicCovers.Projection.GenericPoint

/-! # The function field of the distinguished locus over its projection -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel clear_residue_polynomial)
open KorasRussell.PolynomialCover.Splitting (FibreField)

namespace KorasRussell.PolynomialCover.Projection

/-- The irreducible equation of the projected generic point computes
the actual function field. The equality on all polynomial representatives
specifies the inclusion of the coefficient field and the image of `w`. -/
theorem projection_field {T : Type*} [CommRing T] (I : Ideal T[X]) [I.IsPrime]
    (f : T) (hf : Prime f) (h : (FibreField f)[X]) (hi : Irreducible h)
    (hk : ∀ P : T[X], P ∈ I ↔ h ∣ P.map (residue f)) :
    Module.finrank (FibreField f) (AdjoinRoot h) = h.natDegree ∧
    ∃ e : FractionRing (T[X] ⧸ I) ≃+* AdjoinRoot h,
      ∀ P : T[X], e (algebraMap (T[X] ⧸ I) _ (Ideal.Quotient.mk I P)) =
        AdjoinRoot.mk h (P.map (residue f)) := by
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  have : Fact (Irreducible h) := ⟨hi⟩
  let L := FractionRing (T[X] ⧸ I)
  let π := (AdjoinRoot.mk h).comp (mapRingHom (residue f))
  let ψ := Ideal.Quotient.lift I π (fun P hP ↦ AdjoinRoot.mk_eq_zero.mpr ((hk P).mp hP))
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (hk P).mpr (AdjoinRoot.mk_eq_zero.mp ha)
  let e : L →+* AdjoinRoot h := IsFractionRing.lift hψ
  let η := (algebraMap (T[X] ⧸ I) L).comp (Ideal.Quotient.mk I)
  have he (P : T[X]) : e (η P) = AdjoinRoot.mk h (P.map (residue f)) :=
    (IsFractionRing.lift_algebraMap hψ (Ideal.Quotient.mk I P)).trans rfl
  have hs : Function.Surjective e := by
    intro x
    obtain ⟨H,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨M, b, hb, hM⟩ := clear_residue_polynomial hf H
    have hu : AdjoinRoot.mk h (C (residue f b)) ≠ 0 :=
      (map_ne_zero_iff _ (AdjoinRoot.of.injective_of_degree_ne_zero
        (degree_pos_of_irreducible hi).ne')).mpr (mt (residue_kernel hf _).mp hb)
    refine ⟨η M / η (C b), ?_⟩
    rw [map_div₀, he, he, map_C, div_eq_iff hu, ← hM, _root_.map_mul]
  exact ⟨(AdjoinRoot.powerBasis hi.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hi.ne_zero),
    RingEquiv.ofBijective e ⟨e.injective,hs⟩,he⟩

end KorasRussell.PolynomialCover.Projection
