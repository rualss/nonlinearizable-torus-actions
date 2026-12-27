module

public import KorasRussell.RelativeCancellation.Homogeneous.OpenGenerator
public import KorasRussell.RelativeCancellation.Homogeneous.Congruence
public import KorasRussell.RelativeCancellation.Homogeneous.Descent

/-!
# An integral coordinate agreeing with the first slice

A marked cylinder equivalence supplies a generator on the open part.
Normalize its initial form, compare it on all transverse paths, and remove
the scalar coefficients one power of uv at a time.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

universe u

variable {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] {n m r : ℕ}

theorem matched_generator (hm : 2 ≤ m) (hr : 2 ≤ r)
    (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) {a b : A}
    (hu : e (U k n m) = C a) (hv : e (V k n m r) = C b) :
    ∃ σ ∈ other e, speed k n m r ∣ σ - S k n m r ∧
        other e ≤ generatedAway k (U k n m) (V k n m r) σ := by
  let f := speed k n m r
  have hf : f ≠ 0 := speed_ne_zero _ _ _ _ (by omega) (by omega)
  have : IsDomain (Ground k) := IsLocalization.Away.isDomain _
    (Model.denominator_nonzero (Polynomial.X : Polynomial k) Polynomial.X_ne_zero)
  obtain ⟨θ⟩ := exists_view (k := k) n m r hm hr
  obtain ⟨t,ht,hgen⟩ := other_generator e hu hv
  obtain ⟨c,hc⟩ := first_congruence hm hr e hu hv
  have hc' : e.symm (C c) ∈ other e := ⟨c,rfl⟩
  have h₁ := pure_U k n m r hm hr
  have h₂ := pure_V k n m r hm hr
  have h₃ := pure_S k n m r hm hr
  have hd := positive_shift hm hr
  obtain ⟨w,hw,N,hN,hgen'⟩ := normalized_generator θ (scaled_graded k n m r)
    h₁ h₂ h₃ hd hf (other e) (contains_saturated e hu hv hf) hc' hc ht hgen
  obtain ⟨M,hM⟩ := hgen' hc'
  have htest := scaled_contact h₁ h₂ h₃ hd hN hc hM
  obtain ⟨z,hz,H,hH⟩ := htest.descend hm hr
  let σ := S k n m r + f*H
  have he : w = f^N*σ + z := by
    change w - f^N*S k n m r - z = f^(N+1)*H at hH
    unfold σ
    rw [pow_succ] at hH
    linear_combination hH
  have hσ : σ ∈ other e := by
    apply other_factor e (pow_ne_zero N hf)
    rw [eq_sub_of_add_eq he.symm]
    exact (other e).sub_mem hw (contains_base e hu hv hz)
  exact ⟨σ,hσ,⟨H, add_sub_cancel_left _ _⟩,hgen'.trans (generated_scaled N hz he)⟩

end KorasRussell.Relative.Homogeneous
