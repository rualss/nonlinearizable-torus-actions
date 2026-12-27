module

public import KorasRussell.Cylinders.Linear.UnivariateLeading
public import KorasRussell.Cylinders.Linear.Clearing
public import KorasRussell.Derivations.Conjugation
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# The highest coefficient of a derivation fixing aw+b

Take the maximal degree of D on the coefficient ring. The linear relation
bounds the degree on the free variable. The homogeneous derivation of this
shift is locally nilpotent, so it kills the free variable by divisibility.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.LND

namespace KorasRussell.Cylinders.Linear

variable {k T : Type*} [Field k] [CommRing T] [Algebra k T]

/-- The coefficient of order m in the restriction of D to the coefficients. -/
def extract (D : Derivation k T[X] T[X]) (m : ℕ) : Derivation k T T where
  toFun c := (D (C c)).coeff m
  map_add' c u := by rw [map_add, map_add, coeff_add]
  map_smul' c u := by
    change (D ((CAlgHom (R := k) (A := T)) (c • u))).coeff m = c • (D (C u)).coeff m
    rw [map_smul, D.map_smul, AddMonoidAlgebra.coeff_smul_apply, CAlgHom_apply]
  map_one_eq_zero' := by
    change (D (C 1)).coeff m = 0
    rw [map_one, D.map_one_eq_zero, coeff_zero]
  leibniz' c u := by
    change (D (C (c*u))).coeff m = c • (D (C u)).coeff m + u • (D (C c)).coeff m
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, coeff_add, coeff_C_mul, coeff_C_mul]
    rfl

theorem extract_apply (D : Derivation k T[X] T[X]) (m : ℕ) (c : T) :
    extract D m c = (D (C c)).coeff m := rfl

/-- The homogeneous derivation of shift m. -/
def leadingField (D : Derivation k T[X] T[X]) (m : ℕ) : Derivation k T[X] T[X] :=
  (X : T[X])^m • (coeffDer (extract D m) + (C ((D X).coeff (1+m)) * X) •
    (derivative' (R := T)).restrictScalars k)

theorem leadingField_C (D : Derivation k T[X] T[X]) (m : ℕ) (c : T) :
    leadingField D m (C c) = C (extract D m c) * X^m := by
  have hc : coeffDer (extract D m) (C c) = C (extract D m c) := by
    simpa only [monomial_zero_left] using coeffDer_monomial (extract D m) 0 c
  rw [leadingField, smul_apply, add_apply, smul_apply,
    hc, Derivation.restrictScalars_apply, derivative'_apply, derivative_C, smul_zero, add_zero,
    smul_eq_mul, mul_comm]

theorem leadingField_X (D : Derivation k T[X] T[X]) (m : ℕ) :
    leadingField D m X = C ((D X).coeff (1+m)) * X^(1+m) := by
  have hx : coeffDer (extract D m) X = 0 := by
    simpa [monomial_one_right_eq_X_pow] using coeffDer_monomial (extract D m) 1 1
  rw [leadingField, smul_apply, add_apply, smul_apply,
    hx, Derivation.restrictScalars_apply, derivative'_apply, derivative_X, smul_eq_mul,
    smul_eq_mul, mul_one, zero_add, pow_add, pow_one]
  ring

private theorem greatest [Algebra.FiniteType k T] (D : Derivation k T[X] T[X])
    (h : ∃ t, D (C t) ≠ 0) :
    ∃ m : ℕ, (∀ t, (D (C t)).natDegree ≤ m) ∧ extract D m ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out (R := k) (A := T))
  obtain ⟨r, hr⟩ := h
  let U := (insert r s).filter fun t => D (C t) ≠ 0
  have hU : U.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hr⟩⟩
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image U (fun t => (D (C t)).natDegree) hU
  let m := (D (C c)).natDegree
  refine ⟨m, fun t => ?_, ?_⟩
  · have ht : t ∈ Algebra.adjoin k (s : Set T) := hs.symm ▸ Algebra.mem_top
    induction ht using Algebra.adjoin_induction with
    | mem t ht =>
      by_cases h : D (C t) = 0
      · simp [h]
      · exact hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem ht, h⟩)
    | algebraMap a =>
      rw [← Polynomial.algebraMap_apply, D.map_algebraMap, natDegree_zero]
      exact Nat.zero_le _
    | add f g _ _ hf hg =>
      rw [map_add, map_add]
      exact (natDegree_add_le _ _).trans (max_le hf hg)
    | mul f g _ _ hf hg =>
      rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]
      exact (natDegree_add_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans hg) ((natDegree_C_mul_le _ _).trans hf))
  · intro he
    have hu := Derivation.congr_fun he c
    rw [extract_apply, zero_apply] at hu
    exact (leadingCoeff_ne_zero.mpr (Finset.mem_filter.mp hc).2) hu

variable [IsDomain T] {a b : T} {D : Derivation k T[X] T[X]}

private theorem moves_coefficient (ha : a ≠ 0) (h : D (linear a b) = 0) (hne : D ≠ 0) :
    ∃ t : T, D (C t) ≠ 0 := by
  by_contra! hC
  rw [linear, map_add, hC, add_zero, D.leibniz, hC, smul_zero, add_zero, smul_eq_mul] at h
  have hx := (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr ha)
  apply hne
  apply Derivation.ext
  intro f
  rw [zero_apply]
  induction f using Polynomial.induction_on with
  | C c => exact hC c
  | add f g hf hg => rw [map_add, hf, hg, zero_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, D.leibniz, hx, ih, smul_zero, smul_zero, zero_add]

private theorem degree_free {m : ℕ} (hm : ∀ t : T, (D (C t)).natDegree ≤ m)
    (ha : a ≠ 0) (h : D (linear a b) = 0) : (D X).natDegree ≤ 1+m := by
  have he : C a * D X = -(X * D (C a) + D (C b)) := by
    rw [linear, map_add, D.leibniz, smul_eq_mul, smul_eq_mul, add_assoc] at h
    exact eq_neg_of_add_eq_zero_left h
  rw [← natDegree_C_mul ha, he, natDegree_neg]
  exact (natDegree_add_le _ _).trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add natDegree_X_le (hm a)))
    ((hm b).trans (Nat.le_add_left _ _)))

private theorem extract_nilpotent {m : ℕ} (hn : LocallyNilpotent (leadingField D m))
    (hX : leadingField D m X = 0) : LocallyNilpotent (extract D m) := by
  intro t
  have he (j : ℕ) :
      (leadingField D m)^[j] (C t) = C ((extract D m)^[j] t) * X^(j*m) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, Derivation.leibniz, Derivation.leibniz_pow,
        hX, smul_zero, smul_zero, smul_zero, zero_add, leadingField_C, smul_eq_mul,
        Function.iterate_succ_apply', Nat.succ_mul, pow_add]
      ring
  obtain ⟨j,hj⟩ := hn (C t)
  rw [he] at hj
  exact ⟨j, C_eq_zero.mp ((mul_eq_zero.mp hj).resolve_right (pow_ne_zero _ X_ne_zero))⟩

/-- The nonzero leading field on the coefficient algebra fixes the slope. -/
theorem leading_on_coefficients [CharZero k] [Algebra.FiniteType k T]
    (ha : a ≠ 0) (h : D (linear a b) = 0) (hn : LocallyNilpotent D) (hne : D ≠ 0) :
    ∃ δ : Derivation k T T, LocallyNilpotent δ ∧ δ ≠ 0 ∧ δ a = 0 := by
  obtain ⟨m, hm, hδ⟩ := greatest D (moves_coefficient ha h hne)
  have hC (c : T) : Top m (D (C c)) (leadingField D m (C c)) :=
    ⟨hm c, leadingField_C D m c⟩
  have hX : Top (1+m) (D X) (leadingField D m X) :=
    ⟨degree_free hm ha h, leadingField_X D m⟩
  have he := Top.nilpotent hC hX hn
  have heX : leadingField D m X = 0 := by
    apply noLogDerivative _ he
    rw [leadingField_X]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  refine ⟨extract D m, extract_nilpotent he heX, hδ, ?_⟩
  have hL : Top 1 (linear a b) (C a * X) := by
    simpa only [linear, pow_one, add_zero] using
      (Top.monomial a 1).add ((Top.constant b).weaken (by decide : 0 < 1))
  have hz := (hL.derivative hC hX).leading
  rw [h, coeff_zero, map_zero, zero_mul, Derivation.leibniz, heX, smul_zero, zero_add,
    smul_eq_mul, leadingField_C] at hz
  have hu := (mul_eq_zero.mp hz).resolve_left X_ne_zero
  exact C_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right (pow_ne_zero _ X_ne_zero))

end KorasRussell.Cylinders.Linear
