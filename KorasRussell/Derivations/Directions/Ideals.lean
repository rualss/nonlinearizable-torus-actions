module

public import KorasRussell.Derivations.Directions.Annihilation

/-!
# Exact homogeneous ideals of the two direction schemes

The comparison tests containment in an arbitrary ideal of the direction
ring. In particular it uses the original coefficient ideal itself as a
test ideal, with no passage to its radical.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R : Type*} [CommRing R]

theorem family_satisfies (τ : R) (hu : IsUnit (2 : R)) (v : Fin 4 → R) :
    Satisfies (family τ) v ↔ FamilyRelations τ (v 0) (v 1) (v 2) (v 3) := by
  have he : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  conv => lhs; rw [he]
  exact ⟨family_necessary hu, family_sufficient⟩

theorem fixed_satisfies (hu : IsUnit (2 : R)) (v : Fin 4 → R) :
    Satisfies (fixedFourth R) v ↔ FixedRelations (v 0) (v 1) (v 2) (v 3) := by
  have he : v = ![v 0, v 1, v 2, v 3] := by funext i; fin_cases i <;> rfl
  conv => lhs; rw [he]
  exact ⟨fixed_necessary hu, fixed_sufficient⟩

theorem family_le (τ : R) (hu : IsUnit (2 : R)) (I : Ideal (Space R)) :
    equations (family τ) ≤ I ↔
      let f := Ideal.Quotient.mk I
      FamilyRelations (f (C τ)) (f (X 0)) (f (X 1)) (f (X 2)) (f (X 3)) := by
  rw [equations_le_iff, change_family]
  have h : IsUnit (2 : Space R ⧸ I) := by
    simpa only [map_ofNat] using hu.map ((Ideal.Quotient.mk I).comp (C : R →+* Space R))
  exact family_satisfies _ h _

theorem fixed_le (hu : IsUnit (2 : R)) (I : Ideal (Space R)) :
    equations (fixedFourth R) ≤ I ↔
      let f := Ideal.Quotient.mk I
      FixedRelations (f (X 0)) (f (X 1)) (f (X 2)) (f (X 3)) := by
  rw [equations_le_iff, change_fixed]
  have h : IsUnit (2 : Space R ⧸ I) := by
    simpa only [map_ofNat] using hu.map ((Ideal.Quotient.mk I).comp (C : R →+* Space R))
  exact fixed_satisfies h _

theorem familyIdeal (τ : R) (hu : IsUnit (2 : R)) :
    equations (family τ) = Ideal.span
      {X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3,
       C τ * X 1 ^ 2, C τ * X 1 * X 2, X 1 * X 3,
       X 2 ^ 2, X 2 * X 3, X 3 ^ 2} := by
  apply eq_of_forall_ge_iff
  intro I
  rw [family_le τ hu, Ideal.span_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, FamilyRelations]

theorem fixedIdeal (R : Type*) [CommRing R] (hu : IsUnit (2 : R)) :
    equations (fixedFourth R) = Ideal.span
      {X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3,
       X 1 ^ 2, X 1 * X 2, X 1 * X 3, X 2 ^ 2, X 2 * X 3} := by
  apply eq_of_forall_ge_iff
  intro I
  rw [fixed_le hu, Ideal.span_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    ← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow, FixedRelations]

theorem family_second (τ a c d : R) :
    FamilyRelations τ a 1 c d ↔ τ = 0 ∧ a = 0 ∧ d = 0 ∧ c^2 = 0 := by
  constructor
  · rintro ⟨_, hab, _, _, hbb, _, hbd, hcc, _, _⟩
    exact ⟨by simpa using hbb, by simpa using hab, by simpa using hbd, hcc⟩
  · rintro ⟨rfl, rfl, rfl, hcc⟩
    simp [FamilyRelations, hcc]

theorem fixed_fourth (a b c : R) :
    FixedRelations a b c 1 ↔ a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · rintro ⟨_, _, _, had, _, _, hbd, _, hcd⟩
    exact ⟨by simpa using had, by simpa using hbd, by simpa using hcd⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [FixedRelations]

/-- On b = 1 the family is supported at τ = a = c = d = 0, with c squared. -/
theorem familyChart (τ : R) (hu : IsUnit (2 : R)) :
    equations (family τ) ⊔ Ideal.span {X 1 - 1} =
      Ideal.span {X 1 - 1, C τ, X 0, X 3, X 2 ^ 2} := by
  apply eq_of_forall_ge_iff
  intro I
  rw [sup_le_iff, family_le τ hu, Ideal.span_le, Ideal.span_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero, map_pow]
  by_cases h : Ideal.Quotient.mk I (X 1) = 1
  · rw [h, family_second]
    simp
  · simp [h]

/-- On d = 1 the second example has the exact equations a = b = c = 0. -/
theorem fixedChart (R : Type*) [CommRing R] (hu : IsUnit (2 : R)) :
    equations (fixedFourth R) ⊔ Ideal.span {X 3 - 1} =
      Ideal.span {X 3 - 1, X 0, X 1, X 2} := by
  apply eq_of_forall_ge_iff
  intro I
  rw [sup_le_iff, fixed_le hu, Ideal.span_le, Ideal.span_le]
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe,
    ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  by_cases h : Ideal.Quotient.mk I (X 3) = 1
  · rw [h, fixed_fourth]
    simp
  · simp [h]

end KorasRussell.LND.Directions
