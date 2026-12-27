module

public import KorasRussell.Transport.Interpolation

/-!
# Matching the lower conjugation at the two exceptional values of Z

The correction uses a large power of Z and an exact first-order
congruence at Z = b. After approximation, the remaining discrepancy
is a multiple of X² Z (Z−b), by Z⁴ = X² V².
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Jet Approx Perturbation

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {p : Surface R} {A b bi ξ ζ : R} {L U S : Subalgebra k R}

theorem residual_mem (hp : Contains L p) (h : Perturbation p b ξ ζ) (hy : p.y ∈ L)
    (hA : A ∈ L) (hb : b ∈ L) (hi : bi ∈ L) (hξ : ξ ∈ L) (hζ : ζ ∈ L) :
    residual p A b bi ξ ζ ∈ L := by
  obtain ⟨hd,hx,hv⟩ := hp.n_entries hA hb
  have hx' := hp.x
  have hz' := hp.z
  have hv' := hp.v
  unfold Perturbation.residual
  rw [h.aux_dot, parameter_dot]
  simp only [mul_zero,add_zero,constantSecond]
  repeat' first
    | assumption
    | exact L.natCast_mem 2
    | apply L.add_mem
    | apply L.neg_mem
    | apply L.sub_mem
    | apply L.mul_mem
    | apply L.pow_mem

theorem finite_interpolation (P : Powers) (p : Surface R) {t s : R}
    (hts : t*s=1) (n : ℕ) {a : R} (ha : a ∈ lowerAlgebra k p t s) :
    let S := visible k t s (p.patch.N (t^P.m) (t^P.e) p.patch.v).x p.x p.z
    ∃ r ∈ S, ∃ d ∈ lowerAlgebra k p t s, a = r+p.z^n*d := by
  intro S
  let U := lowerAlgebra k p t s
  have ht : t ∈ S := Algebra.subset_adjoin (by simp)
  have hs : s ∈ S := Algebra.subset_adjoin (by simp)
  have hx : p.x ∈ S := Algebra.subset_adjoin (by simp)
  have hz : p.z ∈ S := Algebra.subset_adjoin (by simp)
  have he : (p.patch.N (t^P.m) (t^P.e) p.patch.v).x ∈ S := Algebra.subset_adjoin (by simp)
  have hv : p.patch.v ∈ U := Algebra.subset_adjoin (by simp)
  have hSU : S ≤ U := by
    have Ht : t ∈ U := Algebra.subset_adjoin (by simp)
    have Hs : s ∈ U := Algebra.subset_adjoin (by simp)
    have Hx : p.x ∈ U := Algebra.subset_adjoin (by simp)
    have Hz : p.z ∈ U := Algebra.subset_adjoin (by simp)
    apply Algebra.adjoin_le
    intro x h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact Ht
    · exact Hs
    · rw [Patch.middle_x]
      exact U.sub_mem (U.mul_mem (U.pow_mem Ht _) Hx)
        (U.mul_mem (U.pow_mem (U.sub_mem Hz (U.pow_mem Ht _)) _) hv)
    · exact Hx
    · exact Hz
  apply approx_lower hSU n _ _ ha (hSU hz)
  intro x h
  have exact' {x : R} (h : x ∈ S) : ∃ r ∈ S, ∃ d ∈ U, x = r+p.z^n*d :=
    ⟨x,h,0,U.zero_mem,by simp⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact exact' ht
  · exact exact' hs
  · exact exact' hx
  · exact exact' hz
  · exact approx_v S U (S.pow_mem ht _) hx he hz (S.pow_mem hs _) hSU hv
      (powers_unit hts P.e) (p.patch.middle_x _ _) n

/-- The factor left after imposing the collision value. -/
theorem remove_collision (h : Perturbation p b ξ ζ) (hb : b*bi=1)
    {κ : R} {n : ℕ} (hκ : κ*b^n*A*bi^2 = -bi)
    (hbU : b ∈ U) (hiU : bi ∈ U) (hAU : A ∈ U) (hkU : κ ∈ U)
    (hz : p.z ∈ U) (hv : p.patch.v ∈ U)
    (hr : p.z^n * residual p A b bi ξ ζ ∈ U) :
    ∃ w ∈ U, p.patch.shear b bi - κ*p.z^n*dot (error p A b bi ξ ζ 0 0) =
      -bi + (p.z-b)*w := by
  obtain ⟨d,hd⟩ := sub_dvd_pow_sub_pow (⟨p.z,hz⟩ : U) (⟨b,hbU⟩ : U) n
  have he : p.z^n-b^n = (p.z-b)*d.val := congrArg (fun z : U => (z:R)) hd
  refine ⟨bi^2*p.patch.v - κ*d.val*A*bi^2*(p.patch.v-1) -
      κ*(p.z^n*residual p A b bi ξ ζ), ?_, ?_⟩
  · exact U.sub_mem (U.sub_mem (U.mul_mem (U.pow_mem hiU 2) hv)
      (U.mul_mem (U.mul_mem (U.mul_mem (U.mul_mem hkU d.property) hAU) (U.pow_mem hiU 2))
        (U.sub_mem hv U.one_mem))) (U.mul_mem hkU hr)
  · rw [h.at_collision hb]
    unfold Patch.shear
    rw [show p.patch.z = p.z from rfl]
    linear_combination -κ*A*bi^2*(p.patch.v-1)*he - (p.patch.v-1)*hκ - bi*p.patch.v*hb

theorem correct_variation (h : Perturbation p b ξ ζ) (hb : b*bi=1)
    {κ κ' i a w : R} (hκ : κ*κ'=1) (hi : 2*i=1) (n : ℕ)
    (he : p.patch.shear b bi - κ*p.z^n*dot (error p A b bi ξ ζ 0 0) =
      a + (p.z-b)*(p.z^(n+5)*w))
    {r s : R} (hr : p.patch.D₁ b*r + p.patch.D₂ b*s = -i*κ'*p.patch.v^2*w) :
    a + κ*p.z^n*dot (error p A b bi ξ ζ r s) = p.patch.shear b bi := by
  have h₄ : p.x^2*p.patch.v^2 = p.z^4 := by
    change p.patch.x^2*p.patch.v^2 = p.patch.z^4
    rw [← mul_pow,p.patch.xv,neg_sq,← pow_mul]
  have hmul : 2*κ*i*κ' = 1 := by rw [mul_right_comm 2 κ, hi, one_mul, hκ]
  rw [h.vary_error hb,hr]
  rw [pow_add p.z n] at he
  linear_combination -he + 2*κ*i*κ'*p.z^n*p.z*(p.z-b)*w*h₄ +
    p.z^n*p.z^5*(p.z-b)*w*hmul

end KorasRussell.Stable
