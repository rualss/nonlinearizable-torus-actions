module

public import KorasRussell.RelativeCancellation.Homogeneous.Extension

/-!
# Global relative cancellation for a homogeneous polynomial pair

For m,r ≥ 2 write u = xz − y^m, S = x^r + uy, and xv = S^m + u^(m+1).
A second base of the same polynomial cylinder is isomorphic to the
original triple algebra if it contains both u and v. The isomorphism
can be chosen to preserve the two functions simultaneously.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

open Model Homogeneous

universe u

theorem homogeneousCancellation {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] (m r n : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
    (a b : A) (ha : e (C (u k m)) = C a)
    (hb : e (C (v m Polynomial.X (X 0 ^ (r-1)))) = C b) :
    ∃ φ : Three k ≃ₐ[k] A, φ (u k m) = a ∧ φ (v m Polynomial.X (X 0 ^ (r-1))) = b := by
  obtain ⟨σ,hσ,hcon,hgen⟩ := matched_generator (k := k) (n := n) (m := m) (r := r)
    hm hr e ha hb
  obtain ⟨φ,hφ,hu,hv,hs⟩ := extend_triple hm hr hcon
  have he : (onTriple φ).range = other e := by
    refine le_antisymm (image_subset e hm hr hφ hu hv (mark_mem e ha) (by rwa [hs])) ?_
    have hh := image_contains hm hr hφ hu hv
    rw [hs] at hh
    exact hgen.trans hh
  have hi : Function.Injective (onTriple φ) := hφ.injective.comp (C_injective _ _)
  obtain ⟨χ,hχ⟩ := recover_equiv e _ hi he
  refine ⟨χ, other_injective e ?_, other_injective e ?_⟩
  · rw [hχ, other_eq]
    exact hu.trans (e.symm_apply_eq.mpr ha.symm).symm
  · rw [hχ, other_eq]
    exact hv.trans (e.symm_apply_eq.mpr hb.symm).symm

end KorasRussell.Relative
