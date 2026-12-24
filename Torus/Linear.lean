module

public import Torus.Reflection

/-!
# From a linear involution to eigenvector coordinates

Here linearity means that the pullbacks of the coordinate functions are
linear forms. No diagonalizability assumption is part of the definition.
-/

@[expose] public section

noncomputable section
namespace Torus.Cover

open MvPolynomial Submodule
variable {f : B}

def Linearizable (f : B) : Prop :=
  ∃ j : B ≃ₐ[ℂ] Cover f, ∀ i, star (j (X i)) ∈
    span ℂ (Set.range fun k => j (X k))

theorem diagonalize (hf : Linearizable f) : HasEigenCoordinates f := by
  classical
  obtain ⟨j,hj⟩ := hf
  let x (i : Fin 4) := j (X i)
  let W := span ℂ (Set.range x)
  let v : Bool × Fin 4 → Cover f := fun (s,i) =>
    if s then x i + star (x i) else x i - star (x i)
  have he (k) : star (v k) = v k ∨ star (v k) = -v k := by
    rcases k with ⟨_|_,i⟩
    · right; simp [v, neg_sub]
    · left; simp [v, add_comm]
  have hv : span ℂ (Set.range v) = W := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨⟨s,i⟩,rfl⟩
      have hx : x i ∈ W := subset_span (Set.mem_range_self i)
      cases s
      · exact W.sub_mem hx (hj i)
      · exact W.add_mem hx (hj i)
    · apply span_le.mpr
      rintro _ ⟨i,rfl⟩
      let S := span ℂ (Set.range v)
      have h : (2:ℂ) • x i ∈ S := by
        have h₁ : v (true,i) ∈ S := subset_span ⟨(true,i), rfl⟩
        have h₂ : v (false,i) ∈ S := subset_span ⟨(false,i), rfl⟩
        simpa [v, two_smul, add_add_sub_cancel] using S.add_mem h₁ h₂
      simpa using S.smul_mem (2:ℂ)⁻¹ h
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℂ v
  let _ := Fintype.ofInjective a ha
  have hc : Fintype.card κ ≤ Fintype.card (Fin 4) := by
    rw [← finrank_span_eq_card hl, hs, hv]
    exact finrank_range_le_card x
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hc
  let w := Function.extend ι (v ∘ a) (fun _ => 0)
  have hw (i) : w (ι i) = v (a i) := ι.injective.extend_apply _ _ i
  let g : B →ₐ[ℂ] Cover f := aeval w
  have hg (i) : g (X i) = w i := aeval_X _ _
  have hx (i) : x i ∈ g.range := by
    have h : W ≤ g.range.toSubmodule := by
      rw [← hv, ← hs]
      apply span_le.mpr
      rintro _ ⟨k,rfl⟩
      exact ⟨X (ι k), (hg _).trans (hw _)⟩
    exact h (show x i ∈ W from subset_span (Set.mem_range_self i))
  have surj : Function.Surjective g := by
    intro z
    obtain ⟨p,rfl⟩ := j.surjective z
    change j p ∈ g.range
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq, j.commutes]; exact g.range.algebraMap_mem c
    | add p q hp hq => rw [map_add]; exact g.range.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact g.range.mul_mem hp (hx i)
  have inj : Function.Injective g := by
    have hh := hopfian (j.symm.toAlgHom.comp g).toRingHom (j.symm.surjective.comp surj)
    exact fun _ _ h => hh (congrArg j.symm h)
  refine ⟨AlgEquiv.ofBijective g ⟨inj,surj⟩, fun i => ?_⟩
  change star (g (X i)) = g (X i) ∨ star (g (X i)) = -g (X i)
  rw [hg]
  by_cases hi : ∃ k, ι k = i
  · obtain ⟨k,rfl⟩ := hi
    rw [hw]
    exact he _
  · left
    simp [w, Function.extend_apply' _ _ _ hi]

/-- Proposition 1, for an arbitrary linear matrix in polynomial coordinates. -/
theorem linearizable_iff (hf : ¬ IsUnit f) : Linearizable f ↔ IsCoordinate f := by
  refine ⟨fun h => (reflection hf).mp (diagonalize h), fun h => ?_⟩
  obtain ⟨j,hj⟩ := eigencoordinates_of_coordinate h
  refine ⟨j, fun i => ?_⟩
  have hx : j (X i) ∈ span ℂ (Set.range fun k => j (X k)) :=
    subset_span (Set.mem_range_self i)
  rcases hj i with hi|hi
  · rw [hi]; exact hx
  · rw [hi]; exact neg_mem hx

end Torus.Cover
