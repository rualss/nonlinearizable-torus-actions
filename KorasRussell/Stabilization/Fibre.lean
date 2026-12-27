module

public import KorasRussell.Stabilization.Marked

/-! # The common special fibre of the marked cylinders -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open MvPolynomial Gluing

variable {k : Type*} [CommRing k] {n : ℕ}

abbrev Fibre (k : Type*) [CommRing k] :=
  Total k ⧸ Ideal.span {(C (axis k) : Total k)}

def π (k : Type*) [CommRing k] : Total k →ₐ[k] Fibre k :=
  Ideal.Quotient.mkₐ k _

theorem π_zero_iff (p : Total k) : π k p = 0 ↔ C (axis k) ∣ p :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

def reduction (k : Type*) [CommRing k] (n : ℕ) (hn : 0 < n) :
    Double k n →ₐ[k] Fibre k :=
  PolynomialCover.extend
    (KR.lift k 2 n 2 (π k (C (X 0))) (π k (C (X 1))) (π k (C (X 2))) 0 (by
      have h := (π_zero_iff (C (axis k))).mpr dvd_rfl
      simp only [axis, axisPolynomial, map_neg, map_add, map_mul, map_pow, neg_eq_zero] at h
      rw [zero_pow hn.ne', add_zero]
      exact h))
    (fun i => π k (X i))

@[simp] theorem reduction_t (hn : 0 < n) : reduction k n hn (t k n) = 0 := by
  rw [t, reduction, PolynomialCover.extend_C, KR.lift_t]

@[simp] theorem reduction_xyz (hn : 0 < n) (i : Fin 3) :
    reduction k n hn (xyz k n i) = π k (C (X i)) := by
  fin_cases i <;> simp [xyz, reduction]

@[simp] theorem reduction_X (hn : 0 < n) (i : Fin 2) :
    reduction k n hn (X i) = π k (X i) := PolynomialCover.extend_X _ _ _

variable {f : Plane k →ₐ[k] Double k n}

/-- Agreement on the three coordinates modulo `t` forces every element
of the base to be independent of the two new variables modulo `t`. -/
theorem independent (h : ∀ i, t k n ∣ f (X i) - xyz k n i) (a : Plane k) :
    t k n ∣ f a - C (eval 0 (f a)) := by
  let ρ : Double k n →+* Double k n := C.comp (eval 0)
  have hC (a : Base k n) : ρ (C a) = C a := by simp [ρ]
  have hi (i : Fin 3) : t k n ∣ f (X i) - ρ (f (X i)) := by
    have hh := map_dvd ρ (h i)
    have hxyz : ρ (xyz k n i) = xyz k n i := by
      fin_cases i <;> exact hC _
    rw [show ρ (t k n) = t k n from hC _, map_sub, hxyz] at hh
    exact dvd_sub_trans (h i) (dvd_sub_comm.mp hh)
  change t k n ∣ f a - ρ (f a)
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [show f (C c) = algebraMap k (Double k n) c from f.commutes c,
      MvPolynomial.algebraMap_apply, hC, sub_self]
    exact dvd_zero _
  | add p q hp hq =>
    rw [map_add, map_add]
    convert dvd_add hp hq using 1
    ring
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    convert dvd_add (hp.mul_right (f (X i))) ((hi i).mul_left (ρ (f p))) using 1
    ring

theorem reduction_left (hn : 0 < n) (h : ∀ i, t k n ∣ f (X i) - xyz k n i) :
    (reduction k n hn).toRingHom.comp
      (eval₂Hom f.toRingHom (X : Fin 2 → Double k n)) = (π k).toRingHom := by
  let g := reduction k n hn
  apply MvPolynomial.ringHom_ext
  · intro p
    rw [RingHom.comp_apply, eval₂Hom_C]
    change g (f p) = π k (C p)
    have he : g.comp f = (π k).comp (IsScalarTower.toAlgHom k (Plane k) (Total k)) := by
      apply MvPolynomial.algHom_ext
      intro i
      change g (f (X i)) = π k (C (X i))
      have hi := map_dvd g (h i)
      rw [map_sub, show g (t k n) = 0 from reduction_t hn,
        show g (xyz k n i) = _ from reduction_xyz hn i, zero_dvd_iff, sub_eq_zero] at hi
      exact hi
    exact DFunLike.congr_fun he p
  · intro i
    rw [RingHom.comp_apply, eval₂Hom_X']
    exact reduction_X hn i

/-- An isomorphism on the entire special fibre, with a proof of
surjectivity on arbitrary polynomials. -/
theorem closed_fibre (hn : 0 < n) (hf : f (axis k) = t k n)
    (h : ∀ i, t k n ∣ f (X i) - xyz k n i) :
    Closed (C (axis k)) (eval₂Hom f.toRingHom (X : Fin 2 → Double k n)) := by
  let F : Total k →+* Double k n := eval₂Hom f.toRingHom X
  have he (a) : F (C a) = f a := eval₂Hom_C _ _ _
  rw [closed_iff]
  change (∀ a, F (C (axis k)) ∣ F a → C (axis k) ∣ a) ∧
    (∀ b, ∃ a, F (C (axis k)) ∣ b - F a)
  rw [he, hf]
  constructor
  · intro a ha
    have H := map_dvd (reduction k n hn) ha
    rw [reduction_t, zero_dvd_iff] at H
    exact (π_zero_iff a).mp ((DFunLike.congr_fun (reduction_left hn h) a).symm.trans H)
  · let ρ := Ideal.Quotient.mk (Ideal.span {t k n})
    let S := (ρ.comp F).range
    have hb (a) : ρ (f a) ∈ S := ⟨C a, congrArg ρ (he a)⟩
    have hc (c : k) : ρ (algebraMap k (Double k n) c) ∈ S := by
      rw [← f.commutes]
      exact hb _
    have ha (i : Fin 3) : ρ (xyz k n i) ∈ S := by
      have hi : ρ (f (X i)) = ρ (xyz k n i) :=
        Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))
      rw [← hi]
      exact hb _
    have ht : ρ (t k n) ∈ S := ⟨C (axis k), congrArg ρ ((he _).trans hf)⟩
    have hu (i : Fin 2) : ρ (X i) ∈ S := ⟨X i, congrArg ρ (eval₂Hom_X' _ _ _)⟩
    intro b
    obtain ⟨a, h'⟩ := generated k n ρ S hc ha ht hu b
    exact ⟨a, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h'.symm)⟩

end KorasRussell.Stable
