module

public import KorasRussell.RelativeCancellation.Homogeneous.Recovery

/-!
# Extension from the original threefold

The polynomial transformation with the recovered triple preserves both
marks and fixes the extra indeterminates. Its initial terms imply that the
image of the original triple algebra is saturated along uv.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {k : Type*} [Field k] {m r n : ℕ}

theorem extend_triple (hm : 2 ≤ m) (hr : 2 ≤ r) {σ : Cylinder k n}
    (hσ : speed k n m r ∣ σ - S k n m r) :
    ∃ φ : Cylinder k n →ₐ[k] Cylinder k n,
      (scaling k n m r).Filtered φ ∧ φ (U k n m) = U k n m ∧
      φ (V k n m r) = V k n m r ∧ φ (S k n m r) = σ := by
  obtain ⟨a,b,c,ha,hb,hc,hx,hy,hz⟩ := recovered hm hr hσ
  let φ : Cylinder k n →ₐ[k] Cylinder k n := point a b c X
  refine ⟨φ,?_,?_,?_,?_⟩
  · apply Scaling.filtered_of_generators _ (generated _ _)
    intro p hp
    simp only [generators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range] at hp
    rcases hp with (rfl | rfl | rfl) | ⟨i,rfl⟩
    · exact ⟨_, pure_x _ _ _ _, by rwa [show φ (x k n) = a from point_x _ _ _ _]⟩
    · exact ⟨_, pure_y _ _ _ _, by rwa [show φ (y k n) = b from point_y _ _ _ _]⟩
    · exact ⟨_, pure_z _ _ _ _, by rwa [show φ (z k n) = c from point_z _ _ _ _]⟩
    · exact ⟨_, pure_X _ _ _ _ i, by
        rw [show φ (X i) = X i from point_X _ _ _ _ _]
        exact (pure_X _ _ _ _ _).starts⟩
  · exact (point_U _ _ _ _ _).trans ha
  · unfold φ
    rw [point_V _ _ _ _ _ _ (by omega), ha,hc]
  · unfold φ
    rw [point_S,ha,hb]

abbrev onTriple (φ : Cylinder k n →ₐ[k] Cylinder k n) : Model.Three k →ₐ[k] Cylinder k n :=
  φ.comp (IsScalarTower.toAlgHom k (Model.Three k) (Cylinder k n))

theorem image_saturated {φ : Cylinder k n →ₐ[k] Cylinder k n}
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hφ : (scaling k n m r).Filtered φ)
    (hu : φ (U k n m) = U k n m) (hv : φ (V k n m r) = V k n m r)
    {q : Cylinder k n} (hq : speed k n m r * q ∈ (onTriple φ).range) :
    q ∈ (onTriple φ).range := by
  obtain ⟨p,hp⟩ := hq
  let f := speed k n m r
  let F : Model.Three k := Model.u k m * Model.v m Polynomial.X (X 0 ^ (r-1))
  have hf : C F = f := map_mul _ _ _
  have hn : f ≠ 0 := speed_ne_zero _ _ _ _ (by omega) (by omega)
  have he : φ f = f := by unfold f speed; rw [map_mul,hu,hv]
  change φ (C p) = f*q at hp
  have hd : f ∣ C p := hφ.dvd (pure_speed _ _ _ _ hm hr) he ⟨_,hp⟩
  rw [← hf] at hd
  have hd' : F ∣ p := by simpa only [eval_C] using map_dvd (eval (0 : Fin n → Model.Three k)) hd
  obtain ⟨a,ha⟩ := hd'
  rw [ha,map_mul,hf,map_mul,he,mul_right_inj' hn] at hp
  exact ⟨a,hp⟩

theorem image_contains {φ : Cylinder k n →ₐ[k] Cylinder k n}
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hφ : (scaling k n m r).Filtered φ)
    (hu : φ (U k n m) = U k n m) (hv : φ (V k n m r) = V k n m r) :
    generatedAway k (U k n m) (V k n m r) (φ (S k n m r)) ≤ (onTriple φ).range := by
  let T := (onTriple φ).range
  have ha : U k n m ∈ T := ⟨_,hu⟩
  have hb : V k n m r ∈ T := ⟨_,hv⟩
  have hc : φ (S k n m r) ∈ T := by
    refine ⟨(X 0 : Model.Three k)^r + Model.u k m * X 1,?_⟩
    change φ (C _) = _
    rw [map_add, map_pow, map_mul]
    rfl
  have hbase : base k (U k n m) (V k n m r) ≤ T := Algebra.adjoin_le (Set.pair_subset_iff.mpr ⟨ha,hb⟩)
  intro p hp
  obtain ⟨N,hN⟩ := hp
  have hh : speed k n m r ^ N * p ∈ T := enlarged_le hbase hc hN
  clear hN
  induction N with
  | zero => rwa [pow_zero, one_mul] at hh
  | succ N ih =>
    rw [pow_succ', mul_assoc] at hh
    exact ih (image_saturated hm hr hφ hu hv hh)

section Range

universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {n m r : ℕ} (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A)

theorem image_subset {φ : Cylinder k n →ₐ[k] Cylinder k n}
    (hm : 2 ≤ m) (hr : 2 ≤ r) (hφ : (scaling k n m r).Filtered φ)
    (hu : φ (U k n m) = U k n m) (hv : φ (V k n m r) = V k n m r)
    (ha : U k n m ∈ other e)
    (hs : φ (S k n m r) ∈ other e) : (onTriple φ).range ≤ other e := by
  let M := other e
  have hx : φ (x k n) ∈ M := by
    apply other_factor e (V_ne_zero k n m r (by omega) (by omega))
    have h := congrArg φ (relation k n m r (by omega))
    rw [map_mul, map_add, map_pow, map_mul, map_pow, hu, hv, mul_comm (φ (x k n))] at h
    rw [h]
    exact M.add_mem (M.pow_mem hs _) (M.mul_mem ha (M.pow_mem ha _))
  have hy : φ (y k n) ∈ M := by
    apply other_factor e (U_ne_zero k n m)
    have h : S k n m r = x k n ^ r + U k n m * y k n := rfl
    have hh := congrArg φ h
    rw [map_add, map_pow, map_mul, hu] at hh
    rw [← sub_eq_iff_eq_add'.mpr hh]
    exact M.sub_mem hs (M.pow_mem hx _)
  have hz : φ (z k n) ∈ M := by
    have hx₀ : φ (x k n) ≠ 0 :=
      (map_ne_zero_iff _ hφ.injective).mpr ((map_ne_zero_iff _ (C_injective _ _)).mpr (X_ne_zero _))
    apply other_factor e hx₀
    rw [← map_mul, show x k n * z k n = U k n m + y k n ^ m from
      sub_eq_iff_eq_add.mp (U_eq _ _ _).symm, map_add, map_pow, hu]
    exact M.add_mem ha (M.pow_mem hy _)
  rintro p ⟨q,rfl⟩
  change onTriple φ q ∈ M
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [C_eq_algebraMap k (Fin 3), AlgHom.commutes]
    exact M.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact M.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    apply M.mul_mem hp
    fin_cases i
    · exact hx
    · exact hy
    · exact hz

theorem recover_equiv (ψ : Model.Three k →ₐ[k] Cylinder k n)
    (hi : Function.Injective ψ) (he : ψ.range = other e) :
    ∃ χ : Model.Three k ≃ₐ[k] A, ∀ p, otherMap e (χ p) = ψ p := by
  let j := AlgEquiv.ofInjective ψ hi
  let l := AlgEquiv.ofInjective (otherMap e) (other_injective e)
  let i := Subalgebra.equivOfEq ψ.range (other e) he
  refine ⟨(j.trans i).trans l.symm, fun p => ?_⟩
  exact congrArg (fun c : other e => c.val) (l.apply_symm_apply (i (j p)))

end Range
end KorasRussell.Relative.Homogeneous
