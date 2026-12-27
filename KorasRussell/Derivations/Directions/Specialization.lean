module

public import KorasRussell.Derivations.Directions.Criteria

/-!
# Evaluating selected minors

A few specializations of the base coordinates recover the full quadratic
relations among the direction coordinates. Only powers of two are cancelled.
All evaluations here take place in the coefficient ring itself.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R : Type*} [CommRing R] {τ a b c d : R}

def FamilyRelations (τ a b c d : R) : Prop :=
  a^2 = 0 ∧ a*b = 0 ∧ a*c = 0 ∧ a*d = 0 ∧ τ*b^2 = 0 ∧ τ*b*c = 0 ∧ b*d = 0 ∧
  c^2 = 0 ∧ c*d = 0 ∧ d^2 = 0

def FixedRelations (a b c d : R) : Prop :=
  a^2 = 0 ∧ a*b = 0 ∧ a*c = 0 ∧ a*d = 0 ∧ b^2 = 0 ∧ b*c = 0 ∧ b*d = 0 ∧
  c^2 = 0 ∧ c*d = 0

set_option maxHeartbeats 800000 in
theorem family_necessary (hu : IsUnit (2 : R)) (h : Satisfies (family τ) ![a,b,c,d]) :
    FamilyRelations τ a b c d := by
  have hs : family τ (X 0) = 1 := by rw [family, mkDerivation_X]; rfl
  have hd2 : direction ![a,b,c,d] (2 : Space R) = 0 := by simpa using (direction ![a,b,c,d]).map_natCast 2
  have hd4 : direction ![a,b,c,d] (4 : Space R) = 0 := by simpa using (direction ![a,b,c,d]).map_natCast 4
  have h₁ := h.specialize hs 1 2 0 0 1 0
  have h₂ := h.specialize hs 1 3 0 0 1 0
  have h₃ := h.specialize hs 1 2 0 0 0 1
  have h₄ := h.specialize hs 1 2 1 0 1 0
  have h₅ := h.specialize hs 1 3 1 0 1 0
  have h₆ := h.specialize hs 2 3 1 0 1 0
  have h₇ := h.specialize hs 1 2 1 0 1 1
  have h₈ := h.specialize hs 2 3 1 0 1 1
  have h₉ := h.specialize hs 1 2 1 0 0 1
  have h₁₀ := h.specialize hs 1 3 1 0 0 1
  simp [cross, family, derivation_C, smul_eq_mul, nsmul_eq_mul, map_ofNat, hd2, hd4] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀

  have hac : a*c = 0 := cancel₂ hu (by linear_combination h₁)
  have had : a*d = 0 := cancel₂ hu (by linear_combination h₂)
  have hab : a*b = 0 := cancel₂ hu (by linear_combination h₃)
  have hcc : c^2 = 0 := cancel₄ hu (by linear_combination h₄ - 2*hac)
  have hbc : τ*b*c = 0 := cancel₄ hu (by linear_combination h₆)
  have hbd : b*d = 0 := cancel₄ hu (by linear_combination h₇ - 2*hab)
  have hdd : d^2 = 0 := cancel₄ hu (by linear_combination h₈ - 2*had)
  have hcd : c*d = 0 := cancel₈ hu (by linear_combination h₁₀ - h₅ + 8*hdd + 8*had)
  have hbb : τ*b^2 = 0 := cancel₄ hu (by linear_combination h₅ + 8*τ*hab + 4*hcd + 2*had)
  have haa : a^2 = 0 := cancel₁₆ hu (by
    linear_combination h₉ - 2*hab + 18*hac - 8*had - 4*hbd + 8*hcd - 4*hcc)
  exact ⟨haa, hab, hac, had, hbb, hbc, hbd, hcc, hcd, hdd⟩

set_option maxHeartbeats 800000 in
theorem fixed_necessary (hu : IsUnit (2 : R)) (h : Satisfies (fixedFourth R) ![a,b,c,d]) :
    FixedRelations a b c d := by
  have hs : fixedFourth R (X 0) = 1 := by rw [fixedFourth, mkDerivation_X]; rfl
  have hd2 : direction ![a,b,c,d] (2 : Space R) = 0 := by simpa using (direction ![a,b,c,d]).map_natCast 2
  have hd4 : direction ![a,b,c,d] (4 : Space R) = 0 := by simpa using (direction ![a,b,c,d]).map_natCast 4
  have h₁ := h.specialize hs 1 2 0 0 1 0
  have h₂ := h.specialize hs 1 3 0 0 1 0
  have h₃ := h.specialize hs 1 2 0 1 0 0
  have h₄ := h.specialize hs 1 2 1 0 1 0
  have h₅ := h.specialize hs 1 3 1 0 1 0
  have h₆ := h.specialize hs 2 3 1 0 1 0
  have h₇ := h.specialize hs 1 2 1 0 (-1) 0
  have h₈ := h.specialize hs 1 2 1 1 2 0
  have h₉ := h.specialize hs 1 2 1 1 0 0
  simp [cross, fixedFourth, smul_eq_mul, nsmul_eq_mul, map_ofNat, hd2, hd4] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉

  have hac : a*c = 0 := cancel₂ hu (by linear_combination h₁)
  have had : a*d = 0 := cancel₂ hu (by linear_combination h₂)
  have hab : a*b = 0 := cancel₂ hu (by linear_combination h₃)
  have hcd : c*d = 0 := cancel₄ hu (by linear_combination h₅ - 2*had)
  have hbd : b*d = 0 := cancel₄ hu (by linear_combination h₆)
  have hcc : c^2 = 0 := cancel₈ hu (by linear_combination h₇ - h₄)
  have hbb : b^2 = 0 := cancel₄ hu (by linear_combination h₄ + 8*hab + 4*hcc + 2*hac)
  have hbc : b*c = 0 := cancel₁₆ hu (by
    linear_combination -h₉ + 30*hab - 18*hac + 24*hbb + 4*hcc)
  have haa : a^2 = 0 := cancel₃₂ hu (by
    linear_combination -h₈ - 34*hab + 14*hac - 8*hbb + 16*hbc - 4*hcc)
  exact ⟨haa, hab, hac, had, hbb, hbc, hbd, hcc, hcd⟩

end KorasRussell.LND.Directions
