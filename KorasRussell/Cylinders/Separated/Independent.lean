module

public import KorasRussell.Cylinders.Separated.Translation

/-! # Two linearly independent coefficients in the positive part of x -/

public section
noncomputable section

namespace KorasRussell
open Polynomial
universe u

variable {k T : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing T] [Algebra k T]

omit [CharZero k] [IsAlgClosed k] in
theorem separated_of_proportional (k : Type u) [Field k] [Algebra k T] (f : T[X])
    (hf : 0 < f.natDegree) (h : ∀ i : ℕ, 0 < i → i ≤ f.natDegree →
      ∃ c : k, c • f.leadingCoeff = f.coeff i) :
    ∃ P : Polynomial k, 0 < P.natDegree ∧
      f = C f.leadingCoeff * P.map (algebraMap k T) + C (f.coeff 0) := by
  let s := Finset.Icc 1 f.natDegree
  have H (i : ℕ) : ∃ c : k, i ∈ s → c • f.leadingCoeff = f.coeff i := by
    by_cases hi : i ∈ s
    · obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      obtain ⟨c,hc⟩ := h i hl hu
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose c hc using H
  let P := ∑ i ∈ s, C (c i) * X^i
  have coeff (n : ℕ) : P.coeff n = if n ∈ s then c n else 0 := by
    unfold P
    simp only [finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq]
  have hP : f = C f.leadingCoeff * P.map (algebraMap k T) + C (f.coeff 0) := by
    ext i
    rw [coeff_add,coeff_C_mul,coeff_map,coeff,coeff_C]
    by_cases hi : i ∈ s
    · have hne : i ≠ 0 := ne_of_gt (Finset.mem_Icc.mp hi).1
      rw [ite_eq_left hi,ite_eq_right hne,add_zero,mul_comm,← Algebra.smul_def,hc i hi]
    · rw [ite_eq_right hi,map_zero,mul_zero,zero_add]
      by_cases he : i = 0
      · simp [he]
      · rw [ite_eq_right he]
        exact coeff_eq_zero_of_natDegree_lt (by simp [s] at hi; grind)
  refine ⟨P,?_,hP⟩
  by_contra! hdeg
  have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
  rw [he,map_C,← C_mul,← C_add] at hP
  exact hf.ne' ((congrArg natDegree hP).trans (natDegree_C _))

theorem cylinderXCoefficients (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) :
    let f := φ (C (KR.x k p q d))
    0 < f.natDegree → ∃ j : ℕ, 0 < j ∧ j < f.natDegree ∧
      LinearIndependent k ![f.coeff j, f.coeff f.natDegree] := by
  intro f hf
  have ha : f.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (fun he => by simp [he] at hf)
  by_contra! h
  have H (i : ℕ) (hi : 0 < i) (hu : i ≤ f.natDegree) :
      ∃ c : k, c • f.leadingCoeff = f.coeff i := by
    rcases hu.eq_or_lt with rfl | hl
    · exact ⟨1,by rw [one_smul,coeff_natDegree]⟩
    by_contra! hn
    exact h i hi hl (linearIndependent_fin2.mpr (by rw [coeff_natDegree]; exact ⟨ha,hn⟩))
  obtain ⟨P,hP,hF⟩ := separated_of_proportional k f hf H
  exact cylinderXNotSeparated k T p q d hp hq hc hd φ _ _ ha P hP hF

end KorasRussell
