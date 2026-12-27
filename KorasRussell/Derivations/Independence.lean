module

public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import KorasRussell.Derivations.Distribution

/-!
# Independent fields and rational span

These lemmas use linear independence over the original domain and make all
denominator clearing explicit.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

variable {k B : Type*} [CommRing k] [CommRing B] [IsDomain B] [Algebra k B]

theorem prepend {n : ℕ} (V : Derivation k B B) {v : Fin n → Derivation k B B}
    (hi : LinearIndependent B v) (hv : V ∉ distribution (Set.range v)) :
    LinearIndependent B (Fin.cons V v) := by
  apply LinearIndependent.finCons' _ _ hi
  intro b y hy he
  by_contra hb
  apply hv
  apply distribution_of_smul hb
  rw [eq_neg_of_add_eq_zero_left he]
  exact Submodule.neg_mem _ hy

theorem head_outside {n : ℕ} {V : Derivation k B B} {v : Fin n → Derivation k B B}
    (hi : LinearIndependent B (Fin.cons V v)) :
    V ∉ distribution (Set.range v) := by
  intro hV
  obtain ⟨b, hb, h⟩ := clearDenominator (Set.finite_range _) hV
  apply hb
  apply hi.eq_zero_of_smul_mem_span 0
  rw [Fin.cons_zero]
  refine Submodule.span_mono ?_ h
  rintro _ ⟨i, rfl⟩
  exact ⟨i.succ, ⟨Set.mem_univ _, Fin.succ_ne_zero i⟩, Fin.cons_succ _ _ _⟩

omit [IsDomain B] in
theorem constants_of_singleton {D E : Derivation k B B} (h : E ∈ distribution {D}) :
    constants D ≤ constants E := by
  intro x hx
  have hh : Vanishes {D} (fun _ : Unit => x) (fun _ => 1) := by
    rintro W hw
    obtain rfl := Set.mem_singleton_iff.mp hw
    simpa [test] using mem_constants.mp hx
  simpa [test] using hh.extend h

omit [IsDomain B] in
theorem outside_empty {V : Derivation k B B} (h : V ≠ 0) : V ∉ distribution ∅ := by
  intro hv
  apply h
  ext x
  have hh : Vanishes (∅ : Set (Derivation k B B)) (fun _ : Unit => x) (fun _ => 1) := by
    intro W hw
    exact (Set.notMem_empty W hw).elim
  simpa [test] using hh.extend hv
variable {D E : Derivation k B B}

theorem distinct_independent (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E) :
    LinearIndependent B ![E, D] := by
  have hD : LinearIndependent B ![D] := by
    refine prepend (v := ![]) D (linearIndependent_empty_type) ?_
    simpa only [Matrix.range_empty] using outside_empty hd
  refine prepend E hD ?_
  rw [Matrix.range_cons_empty]
  intro hv
  have hu : D ∈ distribution {E} := by
    simpa only [insert_empty_eq] using
      distribution_exchange (S := ∅) (U := D) (by rwa [insert_empty_eq]) (outside_empty he)
  exact hne (le_antisymm (constants_of_singleton hv) (constants_of_singleton hu))

omit [IsDomain B] in
theorem reverse_three (D E L : Derivation k B B) :
    LinearIndependent B ![D, E, L] → LinearIndependent B ![L, E, D] := by
  intro h
  have e : ![D, E, L] ∘ Fin.revPerm = ![L, E, D] := by
    funext i
    fin_cases i <;> rfl
  rw [← e]
  exact h.comp _ Fin.revPerm.injective

theorem dependentBracket_iff (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E) :
    dependentBracket D E ↔ ⁅D, E⁆ ∈ distribution {E, D} := by
  unfold dependentBracket
  rw [← Matrix.range_cons_cons_empty E D ![]]
  constructor
  · intro h
    by_contra h'
    exact h (reverse_three _ _ _ (prepend _ (distinct_independent hd he hne) h'))
  · intro hv hi
    exact head_outside (V := ⁅D, E⁆) (v := ![E, D]) (reverse_three _ _ _ hi) hv

theorem rank_lower {n : ℕ} {v : Fin n → Derivation k B B}
    (hi : LinearIndependent B v) (hv : Set.range v ⊆ bracketFields D E) :
    (n : Cardinal) ≤ bracketRank D E := by
  have hr : Module.rank B (Submodule.span B (Set.range v)) = n := by
    rw [rank_span hi]
    simpa using Cardinal.mk_range_eq_of_injective hi.injective
  exact hr.symm.le.trans (Submodule.rank_mono (Submodule.span_mono hv))

end KorasRussell.LND
