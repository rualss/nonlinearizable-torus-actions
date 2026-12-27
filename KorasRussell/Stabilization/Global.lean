module

public import KorasRussell.Stabilization.Fibre

/-!
# Globalization over the parameter line

The target with exponent one is polynomial. The finite-precision gluing
theorem can therefore be used with this target, including after composing
a transition from exponent three with a previously globalized step.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

open MvPolynomial Gluing

variable {k : Type*} [Field k] {n : ℕ}

theorem axis_ne_zero (k : Type*) [Field k] : axis k ≠ 0 := by
  intro h
  have he := congrArg (eval (![1, 0, 0] : Fin 3 → k)) h
  simp [axis, axisPolynomial] at he

theorem axis_nonunit (k : Type*) [Field k] : ¬IsUnit (axis k) := by
  intro h
  have he := h.map (eval 0)
  simp [axis, axisPolynomial] at he

theorem t_regular (k : Type*) [Field k] (n : ℕ) (hn : 0 < n) :
    IsLeftRegular (t k n) := by
  have := Bases.domain_kr k 2 n 2 (by decide)
  have he : KR.t k 2 n 2 ≠ 0 := (isRegular_iff_ne_zero.mp (KR.t_regular_of_pos k 2 n 2 hn))
  exact (isRegular_iff_ne_zero.mpr ((map_ne_zero_iff _ (C_injective (Fin 2) (Base k n))).mpr he : t k n ≠ 0)).left

def flattenOne (k : Type*) [Field k] : Double k 1 ≃ₐ[k] Total k :=
  mapAlgEquiv (Fin 2) (KR.exponentOne k 2 2)

theorem flattenOne_t (k : Type*) [Field k] :
    flattenOne k (t k 1) = C (axis k) := by
  rw [flattenOne, t, mapAlgEquiv_apply, map_C]
  exact congrArg C (KR.exponentOne_t k 2 2)

theorem flattenOne_xyz (k : Type*) [Field k] (i : Fin 3) :
    flattenOne k (xyz k 1 i) = C (X i) := by
  have he (a : Base k 1) : flattenOne k (C a) = C (KR.eliminate k 2 2 a) := by
    rw [flattenOne, mapAlgEquiv_apply, map_C]
    rfl
  fin_cases i <;> simp [xyz, he, KR.eliminate]

/-- Passing from a cleared presentation to mutually inverse global maps. -/
theorem OpenStep.global (hn : 0 < n) (ho : OpenStep k 1 n) : Step k 1 n := by
  obtain ⟨F, ⟨hF, hxyz⟩, hgen⟩ := ho
  let e := flattenOne k
  let G := F.comp e.symm.toAlgHom
  let f := G.comp (IsScalarTower.toAlgHom k (Plane k) (Total k))
  let u := fun i : Fin 2 => G (X i)
  have hC (a : Plane k) : f a = G (C a) := rfl
  have hF' (a : Double k 1) : G (e a) = F a := by
    change F (e.symm (e a)) = _
    rw [e.symm_apply_apply]
  have hf : f (axis k) = t k n := by
    rw [hC, ← flattenOne_t, hF', hF]
  have h (i : Fin 3) : t k n ∣ f (X i) - xyz k n i := by
    rw [hC, ← flattenOne_xyz, hF']
    exact hxyz i
  have he : eval₂Hom f.toRingHom u = G.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [eval₂Hom_C]
      exact hC _
    · intro i
      rw [eval₂Hom_X']
      rfl
  have hg : Covers (C (KR.t k 2 n 2)) (eval₂Hom f.toRingHom u) := by
    rw [he]
    intro b
    obtain ⟨l, a, ha⟩ := hgen b
    exact ⟨l, e a, (hF' a).trans ha⟩
  obtain ⟨E, hE, hE'⟩ := glue_polynomial (axis_ne_zero k) (axis_nonunit k) (t_regular k n hn)
    f hf (independent h) (closed_fibre hn hf h) u hg
  refine ⟨e.trans E, ?_, ?_⟩
  · change E (flattenOne k (t k 1)) = _
    rw [flattenOne_t]
    exact hE
  · intro i
    change t k n ∣ E (flattenOne k (xyz k 1 i)) - _
    rw [flattenOne_xyz]
    exact dvd_sub_trans (hE' (X i)) (h i)

/-- The two congruence classes of odd exponents. Only the case of exponent
three is needed to change the polynomial target in the second class. -/
theorem odd_of_transitions
    (transition : ∀ j n : ℕ, Odd j → Odd n → j < n → 4 ∣ n+j → OpenStep k j n)
    (n : ℕ) (hn : Odd n) : Step k 1 n := by
  have h3 := (transition 1 3 (by decide) (by decide) (by decide) (by decide)).global
    (by decide)
  by_cases h : n = 1
  · subst n
    exact Step.refl k 1
  have hpos : 0 < n := hn.pos
  have h₂ : n % 2 = 1 := Nat.odd_iff.mp hn
  by_cases h4 : 4 ∣ n+1
  · exact (transition 1 n (by decide) hn (by omega) h4).global hpos
  exact (h3.toOpen.trans (transition 3 n (by decide) hn (by omega) (by omega))).global hpos

end KorasRussell.Stable
