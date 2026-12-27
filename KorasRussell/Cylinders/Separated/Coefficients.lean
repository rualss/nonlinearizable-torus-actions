module

public import KorasRussell.Cylinders.Separated.InvariantLine

/-!
# Translating an extended ideal

Over a field of characteristic zero, stability under the ordinary
polynomial derivative gives coefficientwise membership.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {k T : Type*} [Field k] [CharZero k] [CommRing T] [Algebra k T]
variable {J : Ideal T[X]} {F : T[X]}

theorem coefficients_of_extended (h : (J.comap C).map C = J) (hf : F ∈ J) (i : ℕ) :
    C (F.coeff i) ∈ J := by
  rw [← h] at hf
  exact Ideal.mem_map_C_iff.mp hf i

omit [CharZero k] in
theorem stable_of_extended (h : (J.comap C).map C = J) : Stable (translation k T) J := by
  intro F hF
  change derivative F ∈ J
  rw [← h, Ideal.mem_map_C_iff]
  intro i
  rw [coeff_derivative]
  exact (J.comap C).mul_mem_right _ (coefficients_of_extended h hF (i+1))

private theorem constant_mem (h : F ∈ J) (hc : ∀ i, 0 < i → C (F.coeff i) ∈ J) :
    C (F.coeff 0) ∈ J := by
  have hd : F.divX ∈ (J.comap C).map C := by
    rw [Ideal.mem_map_C_iff]
    intro i
    rw [coeff_divX]
    exact hc _ (Nat.succ_pos _)
  have := J.mul_mem_left X (Ideal.map_comap_le hd)
  exact (J.add_mem_iff_right this).mp (by rwa [X_mul_divX_add])

include k in
private theorem derivative_coeff (i : ℕ) :
    C ((derivative F).coeff i) ∈ J ↔ C (F.coeff (i+1)) ∈ J := by
  have hn : IsUnit (C ((i : T)+1)) := by
    have hu : IsUnit ((i : k)+1) := isUnit_iff_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero i)
    simpa only [map_add, map_one, map_natCast] using (hu.map (algebraMap k T)).map C
  rw [coeff_derivative, map_mul, J.mul_unit_mem_iff_mem hn]

theorem Stable.coefficients (h : Stable (translation k T) J) (hF : F ∈ J) :
    ∀ i : ℕ, C (F.coeff i) ∈ J := by
  induction F using WellFounded.induction (measure (fun f : T[X] => f.natDegree)).wf with
  | h F ih =>
    have hpos (i : ℕ) (hi : 0 < i) : C (F.coeff i) ∈ J := by
      by_cases h0 : F.natDegree = 0
      · rw [coeff_eq_zero_of_natDegree_lt (h0.trans_lt hi), map_zero]
        exact J.zero_mem
      cases i with
      | zero => exact (lt_irrefl _ hi).elim
      | succ i =>
        apply (derivative_coeff (k := k) i).mp
        exact ih (derivative F) (natDegree_derivative_lt h0) (h _ hF) i
    intro i
    cases i with
    | zero => exact constant_mem hF hpos
    | succ i => exact hpos _ (Nat.succ_pos _)

theorem Stable.positive_coefficients (h : Stable (translation k T) J)
    (hF : derivative F ∈ J) (i : ℕ) (hi : 0 < i) : C (F.coeff i) ∈ J := by
  cases i with
  | zero => exact (lt_irrefl _ hi).elim
  | succ i => exact (derivative_coeff (k := k) i).mp (h.coefficients hF i)

include k in
theorem derivative_not_mem (hj : J ≠ ⊤) (h : (J.comap C).map C = J)
    (hm : F.Monic) (hp : 0 < F.natDegree) : derivative F ∉ J := by
  intro hd
  have hs := coefficients_of_extended h hd (F.natDegree-1)
  have he := (derivative_coeff (k := k) _).mp hs
  rw [Nat.sub_add_cancel hp, hm.coeff_natDegree, map_one] at he
  exact hj (Ideal.eq_top_iff_one _ |>.mpr he)

end KorasRussell.Cylinders.Separated
