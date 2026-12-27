module

public import KorasRussell.Derivations.Directions.Specialization

/-! The quadratic relations imply vanishing on the whole polynomial space. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R : Type*} [CommRing R] {τ a b c d : R}

private theorem kills_two (U : VectorField R) : U 2 = 0 := by
  simpa using U.map_natCast 2

private theorem kills_four (U : VectorField R) : U 4 = 0 := by
  simpa using U.map_natCast 4

theorem kills_family (U : VectorField R) (hx : U (X 0) = 0) (hw : U (X 3) = 0)
    (ht : (C τ : Space R) • U = 0) (j : Fin 4) (hz : j = 1 → U (X 2) = 0) :
    U (family τ (X j)) = 0 := by
  let x : Space R := X 0
  let y : Space R := X 1
  let w := X 3 - C τ * x^2 * y^2
  let z := X 2 - x^2 * w^2
  have hc (p : Space R) : U (C τ * p) = 0 := by
    rw [U.leibniz, derivation_C, smul_zero, add_zero]
    exact Derivation.congr_fun ht p
  have hw' : U w = 0 := by
    rw [show w = X 3 - C τ * (x^2 * y^2) by rw [← mul_assoc], map_sub, hw, hc, sub_zero]
  have hx' : U x = 0 := hx
  fin_cases j
  · simp [family]
  · have hz' : U z = 0 := by
      change U (X 2 - x^2 * w^2) = 0
      simp only [map_sub, hz rfl, U.leibniz, U.leibniz_pow, hx', hw', smul_zero, add_zero, sub_zero]
    change U (family τ (X 1)) = 0
    rw [family, mkDerivation_X]
    change U (2*x*z^2) = 0
    simp only [U.leibniz, U.leibniz_pow, hz', hx', kills_two, smul_zero, add_zero]
  · change U (family τ (X 2)) = 0
    rw [family, mkDerivation_X]
    change U (2*x*w^2) = 0
    simp only [U.leibniz, U.leibniz_pow, hw', hx', kills_two, smul_zero, add_zero]
  · change U (family τ (X 3)) = 0
    rw [family, mkDerivation_X]
    change U (2*C τ*x*y^2 + 4*C τ*x^3*y*z^2) = 0
    rw [show 2*C τ*x*y^2 + 4*C τ*x^3*y*z^2 = C τ * (2*x*y^2 + 4*x^3*y*z^2) by ring, hc]

theorem kills_fixed (U : VectorField R) (hx : U (X 0) = 0) (hy : U (X 1) = 0)
    (hz : U (X 2) = 0) (j : Fin 4) :
    U (fixedFourth R (X j)) = 0 := by
  fin_cases j <;> simp [fixedFourth, hx, hy, hz, kills_two, kills_four]

theorem family_sufficient (h : FamilyRelations τ a b c d) :
    Satisfies (family τ) ![a,b,c,d] := by
  obtain ⟨haa, hab, hac, had, hbb, hbc, hbd, hcc, hcd, hdd⟩ := h
  let v : Fin 4 → R := ![a,b,c,d]
  have ha (i : Fin 4) : v i * v 0 = 0 := by
    fin_cases i <;> simp [v]
    · linear_combination haa
    · linear_combination hab
    · linear_combination hac
    · linear_combination had
  have hd (i : Fin 4) : v i * v 3 = 0 := by
    fin_cases i <;> simp [v] <;> first | exact had | exact hbd | exact hcd | exact pow_two d ▸ hdd
  have hc (i : Fin 4) (hi : i ≠ 1) : v i * v 2 = 0 := by
    fin_cases i <;> simp [v] at *
    · exact hac
    · exact pow_two c ▸ hcc
    · rw [mul_comm, hcd]
  have ht (i j : Fin 4) : τ * (v i * v j) = 0 := by
    by_cases h0 : j = 0
    · rw [h0, ha, mul_zero]
    by_cases h3 : j = 3
    · rw [h3, hd, mul_zero]
    fin_cases i <;> fin_cases j <;> simp [v] at *
    all_goals first
      | linear_combination τ*hab
      | linear_combination τ*hac
      | linear_combination hbb
      | linear_combination hbc
      | linear_combination τ*hcc
      | linear_combination τ*hbd
      | linear_combination τ*hcd
  apply satisfies_of_distinct_products
  intro i j hij
  let U := (C (v i) : Space R) • direction v
  have hu (l : Fin 4) : U (X l) = C (v i * v l) := by
    change C (v i) * direction v (X l) = _
    rw [direction_X, map_mul]
  apply kills_family U
  · rw [hu, ha, map_zero]
  · rw [hu, hd, map_zero]
  · apply derivation_ext
    intro l
    rw [smul_apply, hu, smul_eq_mul, ← map_mul, ht, map_zero, zero_apply]
  · intro hj
    rw [hu, hc i (by rwa [← hj]), map_zero]

theorem fixed_sufficient (h : FixedRelations a b c d) :
    Satisfies (fixedFourth R) ![a,b,c,d] := by
  obtain ⟨haa, hab, hac, had, hbb, hbc, hbd, hcc, hcd⟩ := h
  let v : Fin 4 → R := ![a,b,c,d]
  apply satisfies_of_distinct_products
  intro i j _
  let U := (C (v i) : Space R) • direction v
  have hu (l : Fin 4) (h : v i * v l = 0) : U (X l) = 0 := by
    change C (v i) * direction v (X l) = 0
    rw [direction_X, ← map_mul, h, map_zero]
  apply kills_fixed U
  all_goals apply hu
  all_goals fin_cases i <;> simp [v] <;> first
    | linear_combination haa
    | linear_combination hab
    | linear_combination hac
    | linear_combination had
    | linear_combination hbb
    | linear_combination hbc
    | linear_combination hbd
    | linear_combination hcc
    | linear_combination hcd

end KorasRussell.LND.Directions
