module

public import Mathlib.Tactic.NormNum
public import KorasRussell.Derivations.Conjugation
public import KorasRussell.Derivations.Independence
public import KorasRussell.Derivations.Orbit
public import KorasRussell.Derivations.Transcendence

/-!
# Five fields determine the common transcendence degree in dimension four

If the rank first stops growing at two, the original locally nilpotent fields
form an involutive frame. At three, conjugation by a scalar time yields the
third locally nilpotent field. If neither condition holds there are already
four independent fields. In all cases the argument is algebraic.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

universe u

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
  [UniqueFactorizationMonoid B] [Algebra k B]

variable {D E : Derivation k B B}

omit [CharZero k] [IsDomain B] [UniqueFactorizationMonoid B] in
theorem pair_closed (h : ⁅D, E⁆ ∈ distribution {E, D}) :
    Involutive (distribution {E, D}) := by
  apply distribution_closed
  intro U hu V hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rw [lie_self]
    exact zero_mem_distribution
  · rw [← lie_skew]
    exact neg_mem_distribution h
  · exact h
  · rw [lie_self]
    exact zero_mem_distribution

omit [CharZero k] [IsDomain B] [UniqueFactorizationMonoid B] in
theorem triple_closed
    (hd : ⁅D, ⁅D, E⁆⁆ ∈ distribution {⁅D, E⁆, E, D})
    (he : ⁅E, ⁅D, E⁆⁆ ∈ distribution {⁅D, E⁆, E, D}) :
    Involutive (distribution {⁅D, E⁆, E, D}) := by
  have reverse {U V : Derivation k B B} {S : Set (Derivation k B B)}
      (h : ⁅U, V⁆ ∈ distribution S) : ⁅V, U⁆ ∈ distribution S := by
    rw [← lie_skew V U]
    exact neg_mem_distribution h
  have hl : ⁅D, E⁆ ∈ distribution {⁅D, E⁆, E, D} := mem_distribution (Set.mem_insert _ _)
  apply distribution_closed
  intro U hu V hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
  all_goals first
    | rw [lie_self]; exact zero_mem_distribution
    | assumption
    | apply reverse; assumption

omit [UniqueFactorizationMonoid B] in
theorem third_field (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hl : ⁅D, E⁆ ∉ distribution {E, D})
    (hs : Involutive (distribution {⁅D, E⁆, E, D})) :
    ∃ V : Derivation k B B, LocallyNilpotent V ∧
        distribution {V, E, D} = distribution {⁅D, E⁆, E, D} := by
  have ht : ∃ t : k, pull (hnD.timeEquiv t) E ∉ distribution {E, D} := by
    by_contra! h
    exact hl (hnD.bracket_mem_of_forall_pull h)
  obtain ⟨t, ht⟩ := ht
  have hV := hnD.pull_mem_distribution hs (mem_distribution (by simp))
    (E := E) (mem_distribution (by simp)) t
  have hL := distribution_exchange (S := {E, D}) (U := ⁅D, E⁆) hV ht
  refine ⟨_, hnE.pullback (hnD.timeEquiv t), Set.Subset.antisymm ?_ ?_⟩
  · exact distribution_le (Set.insert_subset hV
      (fun _ hw => mem_distribution (Set.mem_insert_of_mem _ hw)))
  · exact distribution_le (Set.insert_subset hL
      (fun _ hw => mem_distribution (Set.mem_insert_of_mem _ hw)))

theorem trdeg_two (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hl : ⁅D, E⁆ ∈ distribution {E, D}) :
    Algebra.trdeg (common D E) B ≤ 2 := by
  have hs : letters [E, D] = {E, D} := by ext; simp [letters]
  have h := trdeg_le_frame D E hnD hnE [E,D]
    (by simp only [List.forall_mem_cons]; exact ⟨hnE, hnD, by simp⟩)
    (by rw [hs]; exact pair_closed hl)
    (mem_distribution (by rw [hs]; simp)) (mem_distribution (by rw [hs]; simp))
  simpa using h

theorem trdeg_three (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hl : ⁅D, E⁆ ∉ distribution {E, D})
    (hd : ⁅D, ⁅D, E⁆⁆ ∈ distribution {⁅D, E⁆, E, D})
    (he : ⁅E, ⁅D, E⁆⁆ ∈ distribution {⁅D, E⁆, E, D}) :
    Algebra.trdeg (common D E) B ≤ 3 := by
  have ht := triple_closed hd he
  obtain ⟨V, hnV, hs⟩ := third_field hnD hnE hl ht
  have hS : letters [V,E,D] = {V, E, D} := by ext; simp [letters]
  have h := trdeg_le_frame D E hnD hnE [V,E,D]
    (by simp only [List.forall_mem_cons]; exact ⟨hnV, hnE, hnD, by simp⟩)
    (by rw [hS, hs]; exact ht)
    (mem_distribution (by rw [hS]; simp)) (mem_distribution (by rw [hS]; simp))
  simpa using h

omit [CharZero k] [UniqueFactorizationMonoid B] in
theorem rank_two_le (hi : LinearIndependent B ![E, D]) : 2 ≤ bracketRank D E := by
  have hs : Set.range ![E, D] ⊆ bracketFields D E := by
    rw [Matrix.range_cons_cons_empty, Set.pair_subset_iff]
    simp [bracketFields]
  simpa using rank_lower hi hs

omit [CharZero k] [UniqueFactorizationMonoid B] in
theorem rank_three_le (hi : LinearIndependent B ![⁅D, E⁆, E, D]) :
    3 ≤ bracketRank D E := by
  have hs : Set.range ![⁅D, E⁆, E, D] ⊆ bracketFields D E := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union,
      Set.insert_subset_iff, Set.pair_subset_iff]
    simp [bracketFields]
  simpa using rank_lower hi hs

omit [CharZero k] [UniqueFactorizationMonoid B] in
theorem rank_four_le (hi : LinearIndependent B ![⁅D, E⁆, E, D]) (V : Derivation k B B)
    (hv : V ∈ bracketFields D E) (ho : V ∉ distribution {⁅D, E⁆, E, D}) :
    4 ≤ bracketRank D E := by
  have ht : Set.range ![⁅D, E⁆, E, D] = {⁅D, E⁆, E, D} := by
    rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
  have hs : Set.range (Fin.cons V ![⁅D, E⁆, E, D]) ⊆ bracketFields D E := by
    rw [Fin.range_cons, ht, Set.insert_subset_iff, Set.insert_subset_iff, Set.pair_subset_iff]
    exact ⟨hv, by simp [bracketFields]⟩
  have hi' := prepend V hi (by rwa [ht])
  simpa using rank_lower hi' hs

omit [CharZero k] [UniqueFactorizationMonoid B] in
theorem independent_three (hi : LinearIndependent B ![E, D])
    (hl : ⁅D, E⁆ ∉ distribution {E, D}) : LinearIndependent B ![⁅D, E⁆, E, D] :=
  prepend _ hi (by rwa [Matrix.range_cons_cons_empty])

/-- The difficult inequality uses the ordered flow criterion in ranks two
and three. This proof works for arbitrary factorial domains of finite
transcendence degree at most four. -/
theorem trdeg_le_bracketRank (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (hdeg : Algebra.trdeg (common D E) B ≤ 4) :
    Algebra.trdeg (common D E) B ≤ bracketRank D E := by
  have hi := distinct_independent hd he hne
  by_cases hl : ⁅D, E⁆ ∈ distribution {E, D}
  · exact (trdeg_two hnD hnE hl).trans (rank_two_le hi)
  have hi' := independent_three hi hl
  by_cases hdl : ⁅D, ⁅D, E⁆⁆ ∈ distribution {⁅D, E⁆, E, D}
  · by_cases hel : ⁅E, ⁅D, E⁆⁆ ∈ distribution {⁅D, E⁆, E, D}
    · exact (trdeg_three hnD hnE hl hdl hel).trans (rank_three_le hi')
    · exact hdeg.trans (rank_four_le hi' _ (by simp [bracketFields]) hel)
  · exact hdeg.trans (rank_four_le hi' _ (by simp [bracketFields]) hdl)

/-- The finite bracket criterion. No affine presentation or slice is required. -/
theorem commonRank (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (hdeg : Algebra.trdeg k B = 4) :
    Algebra.trdeg k (common D E) + bracketRank D E = 4 := by
  have ht := (trdeg_add_eq k (common D E) (A := B)).trans hdeg
  have hu : Algebra.trdeg (common D E) B ≤ 4 := le_add_self.trans_eq ht
  have hf : Algebra.trdeg (common D E) B < Cardinal.aleph0 :=
    hu.trans_lt (by simp)
  rw [le_antisymm (bracketRank_le D E hf) (trdeg_le_bracketRank hnD hnE hd he hne hu)]
  exact ht

omit [CharZero k] [UniqueFactorizationMonoid B] in
theorem trdeg_ge_iff (R : Subalgebra k B) (n : ℕ) :
    (n : Cardinal) ≤ Algebra.trdeg k R ↔ ∃ x : Fin n → R, AlgebraicIndependent k x := by
  constructor
  · intro hn
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k R
    rw [← hs.cardinalMk_eq_trdeg] at hn
    obtain ⟨e⟩ : Nonempty (Fin n ↪ s) := by
      apply Cardinal.lift_mk_le.{0}.mp
      simpa using hn
    exact ⟨_, hs.1.comp e e.injective⟩
  · rintro ⟨x, hx⟩
    simpa using hx.lift_cardinalMk_le_trdeg

/-- Two algebraically independent common invariants exist if and only if
the first three vector fields are dependent. -/
theorem commonPair (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (hdeg : Algebra.trdeg k B = 4) :
    dependentBracket D E ↔ ∃ x : Fin 2 → common D E, AlgebraicIndependent k x := by
  rw [dependentBracket_iff hd he hne, ← trdeg_ge_iff, Nat.cast_ofNat]
  constructor
  · intro hl
    have hu := trdeg_two hnD hnE hl
    have ht := (trdeg_add_eq k (common D E) (A := B)).trans hdeg
    apply (Cardinal.add_nat_le_add_nat_iff 2).mp
    rw [Nat.cast_ofNat, show (2 + 2 : Cardinal) = 4 by norm_num, ← ht]
    exact add_le_add_right hu _
  · intro hr
    by_contra hl
    have hb := rank_three_le (independent_three (distinct_independent hd he hne) hl)
    have h := (add_le_add hr hb).trans_eq (commonRank D E hnD hnE hd he hne hdeg)
    norm_num at h

end KorasRussell.LND
