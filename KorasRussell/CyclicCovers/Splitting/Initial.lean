module

public import KorasRussell.CyclicCovers.Splitting.Weight
public import KorasRussell.CyclicCovers.Splitting.Definitions

/-! # The initial binomial of a polynomial cover -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {T : Type*} [CommRing T] {r s : ℕ}

theorem scale_map_coeff (r s : ℕ) (Q : T[X]) (k j : ℕ) :
    ((scale r s (Q.map C)).coeff k).coeff j =
      if k = s * j then Q.coeff j else 0 := by
  rw [scale_coeff, coeff_map, expand_C, coeff_C_mul_X_pow]

theorem scale_map_bound (r s : ℕ) (Q : T[X]) :
    (scale r s (Q.map C)).natDegree ≤ s * Q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  ext j
  rw [scale_map_coeff, coeff_zero]
  split
  · rename_i h
    rw [h] at hk
    exact coeff_eq_zero_of_natDegree_lt (Nat.lt_of_mul_lt_mul_left hk)
  · rfl

theorem scale_map_upper (r : ℕ) (hs : 0 < s) (Q : T[X]) :
    (scale r s (Q.map C)).coeff (s * Q.natDegree) =
      C Q.leadingCoeff * X ^ Q.natDegree := by
  ext j
  rw [scale_map_coeff, coeff_C_mul_X_pow]
  by_cases h : j = Q.natDegree
  · simp [h]
  · have h' : s * Q.natDegree ≠ s * j := fun he ↦ h (Nat.mul_left_cancel hs he.symm)
    simp [h, h']

theorem relation_degree (Q g : T[X]) : (relation Q g).natDegree = Q.natDegree := by
  rw [relation, natDegree_sub_C, natDegree_map_eq_of_injective C_injective]

theorem relation_leading (Q g : T[X]) (hQ : 0 < Q.natDegree) :
    (relation Q g).leadingCoeff = C Q.leadingCoeff := by
  rw [relation, leadingCoeff_sub_of_degree_lt, leadingCoeff_map_of_injective C_injective]
  apply degree_C_le.trans_lt
  rw [← natDegree_pos_iff_degree_pos, natDegree_map_eq_of_injective C_injective]
  exact hQ

theorem scale_relation_upper (Q g : T[X]) (hr : 0 < r) (hs : 0 < s)
    (hdeg : r * g.natDegree = s * Q.natDegree) :
    (scale r s (relation Q g)).coeff (s * Q.natDegree) =
      C Q.leadingCoeff * X ^ Q.natDegree - C g.leadingCoeff := by
  rw [relation, _root_.map_sub, coeff_sub, scale_map_upper r hs, scale_C, coeff_map,
    ← hdeg, coeff_expand_mul' hr, coeff_natDegree]

/-- At the two complementary weights the top relation has the full
degree of the defining polynomial in the cover variable. -/
theorem scale_relation_leading (Q g : T[X]) (hQ : 0 < Q.natDegree)
    (hr : 0 < r) (hs : 0 < s) (hdeg : r * g.natDegree = s * Q.natDegree) :
    (scale r s (relation Q g)).leadingCoeff =
      C Q.leadingCoeff * X ^ Q.natDegree - C g.leadingCoeff := by
  have hb : (scale r s (relation Q g)).natDegree ≤ s * Q.natDegree := by
    rw [relation, _root_.map_sub]
    apply (natDegree_sub_le _ _).trans
    apply max_le (scale_map_bound _ _ _)
    rw [scale_C, natDegree_map_eq_of_injective C_injective,
      natDegree_expand, Nat.mul_comm, hdeg]
  have hn : (scale r s (relation Q g)).coeff (s * Q.natDegree) ≠ 0 := by
    rw [scale_relation_upper Q g hr hs hdeg]
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [natDegree_sub_C, natDegree_C_mul_X_pow _ _
      (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ))]
    exact hQ
  rw [leadingCoeff, natDegree_eq_of_le_of_coeff_ne_zero hb hn, scale_relation_upper Q g hr hs hdeg]

theorem scale_relation_degree (Q g : T[X]) (hQ : 0 < Q.natDegree)
    (hr : 0 < r) (hs : 0 < s) (hdeg : r * g.natDegree = s * Q.natDegree) :
    (scale r s (relation Q g)).leadingCoeff.natDegree = Q.natDegree := by
  rw [scale_relation_leading Q g hQ hr hs hdeg, natDegree_sub_C,
    natDegree_C_mul_X_pow _ _ (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ))]

end KorasRussell.PolynomialCover.Splitting
