module

public import KorasRussell.CyclicCovers.Splitting.FibreFactors

/-! # Counting the monic irreducible factors of a squarefree polynomial -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {L : Type*} [Field L] {B : L[X]}

theorem factors_sum_degree [Fintype (factors B)] (hs : Squarefree B) :
    (∑ h : factors B, h.val.natDegree) = B.natDegree := by
  let F : factors B → L[X] := Subtype.val
  have hc : Pairwise (Function.onFun IsCoprime F) := by
    intro x y he
    apply x.property.2.1.coprime_iff_not_dvd.mpr
    intro h
    exact he (Subtype.ext (eq_of_monic_of_associated x.property.1 y.property.1
      (x.property.2.1.associated_of_dvd y.property.2.1 h)))
  have hd : (∏ h, F h) ∣ B :=
    Fintype.prod_dvd_of_coprime hc fun h ↦ h.property.2.2
  have hd' : B ∣ ∏ h, F h := (factors_dvd_iff hs).mpr fun h ↦
    Finset.dvd_prod_of_mem F (Finset.mem_univ _)
  have hn : (∏ h, F h) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦ h.property.2.1.ne_zero
  have he := le_antisymm (natDegree_le_of_dvd hd hs.ne_zero) (natDegree_le_of_dvd hd' hn)
  rw [natDegree_prod_of_monic _ _ (fun h _ ↦ h.property.1)] at he
  exact he

theorem factors_card_le_degree (hs : Squarefree B) :
    Nat.card (factors B) ≤ B.natDegree := by
  have := factors_finite hs.ne_zero
  let := Fintype.ofFinite (factors B)
  rw [← factors_sum_degree hs, Nat.card_eq_fintype_card]
  simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ : factors B ↦ 1)
    (g := fun h ↦ h.val.natDegree) (fun h _ ↦
      natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible h.property.2.1))

theorem factors_card_eq_of_degree (hs : Squarefree B) (n : ℕ)
    (hdeg : ∀ h : factors B, h.val.natDegree = n) :
    Nat.card (factors B) * n = B.natDegree := by
  have := factors_finite hs.ne_zero
  let := Fintype.ofFinite (factors B)
  rw [← factors_sum_degree hs, Nat.card_eq_fintype_card]
  simp [hdeg]

end KorasRussell.PolynomialCover.Splitting
