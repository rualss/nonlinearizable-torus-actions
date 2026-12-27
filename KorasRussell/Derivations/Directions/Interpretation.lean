module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import KorasRussell.Derivations.Directions.Charts
public import KorasRussell.Derivations.Directions.Models
public import KorasRussell.Derivations.Generators
public import KorasRussell.Derivations.LocalNilpotence
public import KorasRussell.Derivations.Restriction

/-!
# Common invariants detected by the direction equations

In the equal-kernel case the two fields are proportional and the kernel has
transcendence degree three. The other cases use the finite bracket criterion.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

universe u

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
theorem direction_nilpotent (v : Fin 4 → k) : LocallyNilpotent (direction v) := by
  apply of_generators _ _ MvPolynomial.adjoin_range_X
  rintro _ ⟨i, rfl⟩
  refine ⟨2, ?_⟩
  change direction v (direction v (X i)) = 0
  rw [direction_X, derivation_C]

omit [CharZero k] in
theorem direction_slice {v : Fin 4 → k} (hv : v ≠ 0) : ∃ s, direction v s = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  refine ⟨C (v i)⁻¹ * X i, ?_⟩
  rw [Derivation.leibniz, derivation_C, smul_zero, add_zero, direction_X,
    smul_eq_mul, ← map_mul, inv_mul_cancel₀ hi, map_one]

omit [CharZero k] in
theorem space_trdeg (k : Type*) [Field k] : Algebra.trdeg k (Space k) = 4 := by
  simp [Space, MvPolynomial.trdeg_of_isDomain]

theorem equal_kernel {D E : VectorField k} (hE : LocallyNilpotent E)
    {s : Space k} (hs : E s = 1) (he : constants D = constants E) :
    (∀ i j l, minor D E i j l = 0) ∧
    ∃ x : Fin 2 → common D E, AlgebraicIndependent k x := by
  have h : D - D s • E = 0 := by
    refine determined_localSlice hE (s := s) (by rw [hs]; exact one_ne_zero)
      (by rw [hs, E.map_one_eq_zero]) ?_ ?_
    · intro a ha
      have hd : D a = 0 := mem_constants.mp (he.symm ▸ ha)
      rw [mem_constants, sub_apply, smul_apply, hd, show E a = 0 from ha, smul_zero, sub_zero]
    · rw [sub_apply, smul_apply, hs, smul_eq_mul, mul_one, sub_self]
  constructor
  · intro i j l
    rw [sub_eq_zero.mp h]
    simp [minor, Matrix.det_fin_three, smul_eq_mul]
    ring
  · rw [← trdeg_ge_iff, common, he, inf_idem]
    have ht : Algebra.trdeg k (Polynomial (constants E)) = 4 := by
      exact (AlgEquiv.trdeg_eq (R := k) (A := Polynomial (constants E)) (A' := Space k)
        ((sliceEquiv hE hs).restrictScalars k)).trans (space_trdeg k)
    rw [← trdeg_add_eq k (constants E), Polynomial.trdeg_of_isDomain] at ht
    apply (Cardinal.add_nat_le_add_nat_iff 1).mp
    rw [Nat.cast_one, ht]
    norm_num

theorem directionsCriterion (D : VectorField k) (hD : LocallyNilpotent D) (hne : D ≠ 0)
    (v : Fin 4 → k) (hv : v ≠ 0) :
    (∀ i j l, minor D (direction v) i j l = 0) ↔
      ∃ x : Fin 2 → common D (direction v), AlgebraicIndependent k x := by
  obtain ⟨s, hs⟩ := direction_slice hv
  have hE := direction_nilpotent v
  have he : direction v ≠ 0 := by
    intro he
    rw [he, zero_apply] at hs
    exact zero_ne_one hs
  by_cases hk : constants D = constants (direction v)
  · have hh := equal_kernel hE hs hk
    exact iff_of_true hh.1 hh.2
  let g : ULift.{u} (Fin 4) → Space k := fun i => X i.down
  have hg : Algebra.adjoin k (Set.range g) = ⊤ := by
    have hr : Set.range g = Set.range (X : Fin 4 → Space k) := by
      exact Set.Subset.antisymm (by rintro _ ⟨i, rfl⟩; exact ⟨i.down, rfl⟩)
        (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i⟩, rfl⟩)
    rw [hr]
    exact MvPolynomial.adjoin_range_X
  rw [← commonPairMinors D _ hD hE hne he hk (space_trdeg k) g hg]
  exact ⟨fun h i j l => h i.down j.down l.down, fun h i j l => h ⟨i⟩ ⟨j⟩ ⟨l⟩⟩

theorem familyNoPair {τ : k} (hτ : τ ≠ 0) {v : Fin 4 → k} (hv : v ≠ 0) :
    ¬∃ x : Fin 2 → common (family τ) (direction v), AlgebraicIndependent k x := by
  obtain ⟨hl, hs, _⟩ := familyPolynomial τ
  have hd : family τ ≠ 0 := by
    intro h
    rw [h, zero_apply] at hs
    exact zero_ne_one hs
  rw [← directionsCriterion _ hl hd _ hv]
  intro h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let w : Fin 4 → k := fun j => if i = j then (v i)⁻¹ else 0
  have hw : (∑ j, v j * w j) = 1 := by simp [w, hi]
  exact hτ (familyObstruction τ (isUnit_iff_ne_zero.mpr two_ne_zero) v w hw h)

theorem noDirections (k : Type*) [Field k] [CharZero k] :
    ∃ D : VectorField k, LocallyNilpotent D ∧ D (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) k ≃ₐ[k] constants D) ∧
      ∀ v : Fin 4 → k, v ≠ 0 → ¬∃ x : Fin 2 → common D (direction v), AlgebraicIndependent k x := by
  obtain ⟨hl, hs, he⟩ := familyPolynomial (1 : k)
  exact ⟨_, hl, hs, he, fun _ hv => familyNoPair one_ne_zero hv⟩

theorem oneDirection (k : Type*) [Field k] [CharZero k] :
    ∃ D : VectorField k, LocallyNilpotent D ∧ D (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) k ≃ₐ[k] constants D) ∧
      ∀ v : Fin 4 → k, v ≠ 0 →
        ((∃ x : Fin 2 → common D (direction v), AlgebraicIndependent k x) ↔
          v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0) := by
  obtain ⟨hl, hs, he⟩ := fixedPolynomial k
  have hd : fixedFourth k ≠ 0 := by
    intro h
    rw [h, zero_apply] at hs
    exact zero_ne_one hs
  refine ⟨_, hl, hs, he, fun v hv => ?_⟩
  rw [← directionsCriterion _ hl hd _ hv]
  exact fixed_points (isUnit_iff_ne_zero.mpr two_ne_zero) _

end KorasRussell.LND.Directions
