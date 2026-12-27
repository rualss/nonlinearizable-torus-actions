module

public import KorasRussell.Derivations.Directions.Ideals

/-! The other projective charts and the obstruction over rings with nilpotents. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R : Type*} [CommRing R]

theorem empty_chart (I : Ideal (Space R)) (i : Fin 4) (h : X i ^ 2 ∈ I) :
    I ⊔ Ideal.span {X i - 1} = ⊤ := by
  apply (Ideal.eq_top_iff_one _).mpr
  have hh : (X i : Space R)^2 - (X i + 1)*(X i - 1) = 1 := by ring
  suffices (X i : Space R)^2 - (X i + 1)*(X i - 1) ∈ I ⊔ Ideal.span {X i - 1} by
    rwa [hh] at this
  exact Ideal.sub_mem _ (le_sup_left (a := I) h)
    (le_sup_right (a := I) (b := Ideal.span {X i - 1}) (Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)))

theorem familyOtherCharts (τ : R) (hu : IsUnit (2 : R)) (i : Fin 4) (hi : i ≠ 1) :
    equations (family τ) ⊔ Ideal.span {X i - 1} = ⊤ := by
  apply empty_chart
  rw [familyIdeal τ hu]
  apply Ideal.subset_span
  fin_cases i <;> simp at hi ⊢

theorem fixedOtherCharts (R : Type*) [CommRing R] (hu : IsUnit (2 : R)) (i : Fin 4)
    (hi : i ≠ 3) : equations (fixedFourth R) ⊔ Ideal.span {X i - 1} = ⊤ := by
  apply empty_chart
  rw [fixedIdeal R hu]
  apply Ideal.subset_span
  fin_cases i <;> simp at hi ⊢

theorem familyObstruction (τ : R) (hu : IsUnit (2 : R)) (v w : Fin 4 → R)
    (hun : (∑ i, v i * w i) = 1) (h : ∀ i j l, minor (family τ) (direction v) i j l = 0) :
    τ = 0 := by
  obtain ⟨haa, hab, hac, had, hbb, hbc, hbd, hcc, hcd, hdd⟩ :=
    (family_satisfies τ hu v).mp h
  have he : τ * (∑ i, v i * w i)^2 = 0 := by
    rw [Fin.sum_univ_four]
    linear_combination τ * w 0^2 * haa + 2 * τ * w 0 * w 1 * hab +
      2 * τ * w 0 * w 2 * hac + 2 * τ * w 0 * w 3 * had + w 1^2 * hbb +
      2 * w 1 * w 2 * hbc + 2 * τ * w 1 * w 3 * hbd + τ * w 2^2 * hcc +
      2 * τ * w 2 * w 3 * hcd + τ * w 3^2 * hdd
  simpa only [hun, one_pow, mul_one] using he

theorem fixed_points [IsDomain R] (hu : IsUnit (2 : R)) (v : Fin 4 → R) :
    Satisfies (fixedFourth R) v ↔ v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  rw [fixed_satisfies hu]
  constructor
  · rintro ⟨ha, _, _, _, hb, _, _, hc, _⟩
    exact ⟨eq_zero_of_pow_eq_zero ha, eq_zero_of_pow_eq_zero hb, eq_zero_of_pow_eq_zero hc⟩
  · rintro ⟨ha,hb,hc⟩
    simp [ha,hb,hc,FixedRelations]

end KorasRussell.LND.Directions
