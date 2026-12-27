module

public import KorasRussell.Cylinders.Linear.FibreData

/-!
# Every nonzero fibre of x is a plane

The maps and their kernels are proved directly, so the subsequent
comparison with a different polynomial decomposition uses the marked
function itself.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Cylinders.Linear

variable {k : Type*} [Field k] (p q d : ℕ) {α : k} (hα : α ≠ 0)

theorem fibre_solution {A : Type*} [CommRing A] [Algebra k A] (z t : A) (hα : α ≠ 0) :
    algebraMap k A α + algebraMap k A α ^ d *
      (algebraMap k A (α^d)⁻¹ * (-(algebraMap k A α + z^p + t^q))) + z^p + t^q = 0 := by
  rw [← map_pow, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero d hα), map_one]
  ring

def ordinaryMap : KR k p q d →ₐ[k] Plane k :=
  KR.lift k p q d (C α) (C (α^d)⁻¹ * (-(C α + X 0^p + X 1^q))) (X 0) (X 1)
    (by simpa only [algebraMap_eq] using fibre_solution p q d (X 0 : Plane k) (X 1) hα)

private theorem ordinary_surjective : Function.Surjective (ordinaryMap p q d hα) := by
  let ψ := aeval ![KR.z k p q d, KR.t k p q d] (R := k)
  have he : (ordinaryMap p q d hα).comp ψ = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ψ, ordinaryMap]
  intro f
  exact ⟨ψ f, DFunLike.congr_fun he f⟩

private theorem factor {S : Type*} [CommRing S] [Algebra k S]
    (π : KR k p q d →ₐ[k] S) (hx : π (KR.x k p q d) = algebraMap k S α) :
    ∃ ψ : Plane k →ₐ[k] S, ψ.comp (ordinaryMap p q d hα) = π := by
  let x := KR.x k p q d
  let y := KR.y k p q d
  let z := KR.z k p q d
  let t := KR.t k p q d
  let ψ : Plane k →ₐ[k] S := aeval ![π z, π t]
  change π x = _ at hx
  have hy : algebraMap k S α + algebraMap k S α ^ d * π y + π z^p + π t^q = 0 := by
    rw [← hx, ← map_pow, ← map_mul, ← map_add, ← map_pow, ← map_add, ← map_pow, ← map_add]
    exact (congrArg π (KR.rel k p q d)).trans (map_zero _)
  have he : ψ.comp (ordinaryMap p q d hα) = π := by
    apply KR.hom_ext
    · change ψ (ordinaryMap p q d hα x) = π x
      rw [hx, show ordinaryMap p q d hα x = C α from KR.lift_x _ _ _ _ _ _ _ _ _]
      exact ψ.commutes α
    · apply (IsUnit.pow d ((isUnit_iff_ne_zero.mpr hα).map (algebraMap k S))).mul_right_inj.mp
      have hy' : ordinaryMap p q d hα (KR.y k p q d) =
          C (α^d)⁻¹ * (-(C α + X 0^p + X 1^q)) := KR.lift_y _ _ _ _ _ _ _ _ _
      rw [AlgHom.comp_apply, hy']
      simp only [ψ, map_mul, map_neg, map_add, map_pow, aeval_C, aeval_X]
      have h := fibre_solution p q d (π z) (π t) hα
      change algebraMap k S α ^ d * (algebraMap k S (α ^ d)⁻¹ *
        (-(algebraMap k S α + (π z)^p + (π t)^q))) = algebraMap k S α ^ d * π y
      linear_combination h - hy
    · simp [ordinaryMap, ψ, z]
    · simp [ordinaryMap, ψ, t]
  exact ⟨ψ, he⟩

private theorem ordinary_kernel (a : KR k p q d) :
    ordinaryMap p q d hα a = 0 ↔ KR.x k p q d - algebraMap k _ α ∣ a := by
  let I := Ideal.span {KR.x k p q d - algebraMap k (KR k p q d) α}
  let π := Ideal.Quotient.mkₐ k I
  obtain ⟨ψ, he⟩ := factor p q d hα (S := KR k p q d ⧸ I) π (by
    rw [← π.commutes, ← sub_eq_zero, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  constructor
  · intro h
    have hu : π a = 0 := by rw [← he, AlgHom.comp_apply, h, map_zero]
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hu)
  · rintro ⟨g, rfl⟩
    rw [map_mul, map_sub, AlgHom.commutes,
      show ordinaryMap p q d hα (KR.x k p q d) = algebraMap k _ α from KR.lift_x _ _ _ _ _ _ _ _ _,
      sub_self, zero_mul]

theorem ordinary_fibre :
    Ordinary (ordinaryMap p q d hα) (KR.x k p q d - algebraMap k _ α) := by
  refine ⟨ordinary_kernel p q d hα, ordinary_surjective p q d hα, ?_⟩
  intro u hu
  obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨c, rfl⟩

end KorasRussell.Cylinders.Linear
