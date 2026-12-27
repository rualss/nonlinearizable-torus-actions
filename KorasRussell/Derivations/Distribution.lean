module

public import KorasRussell.Derivations.BracketDefinitions
public import Mathlib.Tactic.Ring

/-!
# Rational distributions and their brackets

The pairing is a finite sum. Its derivative introduces a commutator and
another pairing, with differentiated coefficients and arguments. This
permits an algebraic proof of involutivity without extending derivations
to the fraction field.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {S T : Set (Derivation k B B)} {U V : Derivation k B B}

section Tests

variable (x c : ι → B) (y d : κ → B)

theorem test_join (U : Derivation k B B) :
    test (Sum.elim x y) (Sum.elim c d) U = test x c U + test y d U := by
  simp only [test, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem test_scale (a : B) (U : Derivation k B B) :
    test x (fun i => a * c i) U = a * test x c U := by
  simp only [test, Finset.mul_sum, mul_assoc]

theorem test_sub (U V : Derivation k B B) :
    test x c (U - V) = test x c U - test x c V := by
  simp only [test, sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem test_smul (a : B) (U : Derivation k B B) :
    test x c (a • U) = a * test x c U := by
  simp only [test, smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

theorem test_derivative (U V : Derivation k B B) :
    U (test x c V) = test (Sum.elim x (U ∘ x)) (Sum.elim (U ∘ c) c) V +
      test x c ⁅U, V⁆ := by
  rw [test_join]
  simp only [test, map_sum, Derivation.leibniz, smul_eq_mul, Function.comp_apply,
    Derivation.commutator_apply, ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun i => by ring

end Tests

/-- Finite linear combinations may be indexed by any finite type. -/
theorem Vanishes.extend {x c : ι → B} (h : Vanishes S x c) (hV : V ∈ distribution S) :
    test x c V = 0 := by
  let e := (Fintype.equivFin ι).symm
  have he (W : Derivation k B B) :
      test (x ∘ e) (c ∘ e) W = test x c W := e.sum_comp (fun i => c i * W (x i))
  rw [← he V]
  exact hV _ _ _ (fun W hW => (he W).trans (h W hW))

theorem mem_distribution (h : V ∈ S) : V ∈ distribution S :=
  fun _ _ _ hx => hx V h

theorem distribution_le (h : S ⊆ distribution T) : distribution S ⊆ distribution T :=
  fun _ hV n x c hx => hV n x c (fun _ hW => hx.extend (h hW))

theorem distribution_mono (h : S ⊆ T) : distribution S ⊆ distribution T :=
  distribution_le fun _ hV => mem_distribution (h hV)

theorem zero_mem_distribution : (0 : Derivation k B B) ∈ distribution S := by
  intro n x c _
  simp [test]

theorem neg_mem_distribution (h : U ∈ distribution S) : -U ∈ distribution S := by
  intro n x c hx
  rw [← zero_sub, test_sub, hx.extend zero_mem_distribution, hx.extend h, sub_zero]

theorem distribution_closed (h : ∀ U ∈ S, ∀ V ∈ S, ⁅U, V⁆ ∈ distribution S) :
    Involutive (distribution S) := by
  have extend (U : Derivation k B B) (hU : ∀ V ∈ S, ⁅U, V⁆ ∈ distribution S)
      (V : Derivation k B B) (hV : V ∈ distribution S) : ⁅U, V⁆ ∈ distribution S := by
    intro n x c hx
    have hh : Vanishes S (Sum.elim x (U ∘ x)) (Sum.elim (U ∘ c) c) := by
      intro W hW
      have hw := test_derivative x c U W
      rw [hx W hW, map_zero, hx.extend (hU W hW), add_zero] at hw
      exact hw.symm
    have hv := test_derivative x c U V
    rw [hx.extend hV, map_zero, hh.extend hV, zero_add] at hv
    exact hv.symm
  intro U hU V hV
  refine extend U ?_ V hV
  intro W hW
  rw [← lie_skew]
  exact neg_mem_distribution (extend W (h W hW) U hU)

theorem Vanishes.differentiate {x c : ι → B} (h : Vanishes S x c) (hs : Involutive S)
    (hU : U ∈ S) : Vanishes S (Sum.elim x (U ∘ x)) (Sum.elim (U ∘ c) c) := by
  intro V hV
  have hv := test_derivative x c U V
  rw [h V hV, map_zero, h _ (hs U hU V hV), add_zero] at hv
  exact hv.symm

theorem test_cancel {x c : ι → B} (hx : Vanishes S x c) (hV : V ∈ distribution (insert U S)) :
    test x c U • V - test x c V • U ∈ distribution S := by
  intro n y d hy
  have hh : Vanishes (insert U S) (Sum.elim y x)
      (Sum.elim (fun i => test x c U * d i) (fun i => -(test y d U) * c i)) := by
    intro W hW
    rw [test_join, test_scale, test_scale]
    rcases Set.mem_insert_iff.mp hW with rfl | hW
    · ring
    · rw [hy W hW, hx W hW, mul_zero, mul_zero, add_zero]
  have hv := hh.extend hV
  rw [test_join, test_scale, test_scale, neg_mul, ← sub_eq_add_neg, mul_comm (test y d U)] at hv
  rw [test_sub, test_smul, test_smul, hv]

theorem exists_test (h : U ∉ distribution S) :
    ∃ (n : ℕ) (x c : Fin n → B), Vanishes S x c ∧ test x c U ≠ 0 := by
  change ¬∀ n (x c : Fin n → B), Vanishes S x c → test x c U = 0 at h
  push Not at h
  exact h

theorem clearDenominator [IsDomain B] (hS : S.Finite) (hV : V ∈ distribution S) :
    ∃ b : B, b ≠ 0 ∧ b • V ∈ Submodule.span B S := by
  classical
  induction S, hS using Set.Finite.induction_on generalizing V with
  | empty =>
    have hv : V = 0 := by
      ext x
      have hh : Vanishes (∅ : Set (Derivation k B B)) (fun _ : Unit => x) (fun _ => 1) :=
        by intro W hw; exact (Set.notMem_empty W hw).elim
      simpa [test] using hh.extend hV
    exact ⟨1, one_ne_zero, by rw [hv, smul_zero]; exact Submodule.zero_mem _⟩
  | @insert U S _ hS ih =>
    let P := Submodule.span B (insert U S)
    have hsub : Submodule.span B S ≤ P := Submodule.span_mono (Set.subset_insert U S)
    by_cases hU : U ∈ distribution S
    · obtain ⟨b, hb, hv⟩ := ih (distribution_le (Set.insert_subset hU (fun _ => mem_distribution)) hV)
      exact ⟨b, hb, hsub hv⟩
    obtain ⟨n, x, c, hx, hn⟩ := exists_test hU
    obtain ⟨b, hb, hv⟩ := ih (test_cancel hx hV)
    have hu : U ∈ P := Submodule.subset_span (Set.mem_insert _ _)
    refine ⟨b * test x c U, mul_ne_zero hb hn, ?_⟩
    rw [mul_smul]
    have hmem := P.add_mem (hsub hv) (P.smul_mem b (P.smul_mem (test x c V) hu))
    rwa [smul_sub, sub_add_cancel] at hmem

theorem distribution_of_smul [IsDomain B] {b : B} (hb : b ≠ 0)
    (h : b • V ∈ Submodule.span B S) : V ∈ distribution S := by
  intro n x c hx
  have hh (U : Derivation k B B) (hU : U ∈ Submodule.span B S) : test x c U = 0 := by
    induction hU using Submodule.span_induction with
    | mem W hw => exact hx W hw
    | zero => simp [test]
    | add W Z _ _ hw hz =>
      rw [show test x c (W + Z) = test x c W + test x c Z by
          simp only [test, add_apply, mul_add, Finset.sum_add_distrib], hw, hz, add_zero]
    | smul a W _ hw => rw [test_smul, hw, mul_zero]
  exact (mul_eq_zero.mp (by rw [← test_smul, hh _ h])).resolve_left hb

/-- On finite families the tests detect exactly the ordinary linear span after
clearing denominators. -/
theorem mem_distribution_iff [IsDomain B] (hS : S.Finite) :
    V ∈ distribution S ↔ ∃ b : B, b ≠ 0 ∧ b • V ∈ Submodule.span B S :=
  ⟨clearDenominator hS, fun ⟨_, hb, h⟩ => distribution_of_smul hb h⟩

theorem distribution_exchange [IsDomain B] (hV : V ∈ distribution (insert U S))
    (h : V ∉ distribution S) : U ∈ distribution (insert V S) := by
  obtain ⟨n, x, c, hx, hn⟩ := exists_test h
  intro m y d hy
  have hh : Vanishes S y d := fun W hW => hy W (Set.mem_insert_of_mem _ hW)
  have he := hh.extend (test_cancel hx hV)
  rw [test_sub, test_smul, test_smul, hy V (Set.mem_insert _ _), mul_zero,
      zero_sub, neg_eq_zero] at he
  exact (mul_eq_zero.mp he).resolve_left hn

end KorasRussell.LND
