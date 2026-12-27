module

public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.LinearCombination
public import KorasRussell.Derivations.Rank

/-!
# Generator matrices for the bracket criterion

The module rank of the five fields agrees with the matrix rank over the
fraction field for every finite generating family. The common-pair condition
reduces to vanishing of the order-three minors in the original ring.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

universe u

variable {k B : Type u} [CommRing k] [CommRing B] [IsDomain B] [Algebra k B]
variable {ι : Type u}

/-- Values on generators, regarded as a vector over the fraction field. -/
def values (g : ι → B) : Derivation k B B →ₗ[B] (ι → FractionRing B) where
  toFun V i := algebraMap B _ (V (g i))
  map_add' V W := by ext i; simp
  map_smul' a V := by ext i; simp [Algebra.smul_def]

omit [IsDomain B] in
theorem values_injective (g : ι → B) (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    Function.Injective (values (k := k) g) := by
  intro V W h
  apply Derivation.ext_of_adjoin_eq_top _ hg
  rintro _ ⟨i, rfl⟩
  exact IsFractionRing.injective B (FractionRing B) (congrFun h i)

theorem rank_values [Finite ι] (g : ι → B) (hg : Algebra.adjoin k (Set.range g) = ⊤)
    {n : ℕ} (v : Fin n → Derivation k B B) :
    Module.rank B (Submodule.span B (Set.range v)) =
      (Matrix.of fun i j => algebraMap B (FractionRing B) (v i (g j))).rank := by
  let M := Matrix.of fun i j => algebraMap B (FractionRing B) (v i (g j))
  have hr : Set.range M.row = values (k := k) g '' Set.range v :=
    Set.range_comp (values (k := k) g) v
  have := Module.Finite.span_of_finite (FractionRing B) (Set.finite_range M.row)
  change _ = (M.rank : Cardinal)
  rw [← M.finrank_span_range_row, Module.finrank_eq_rank, hr,
      ← rank_map_eq (values_injective g hg), Submodule.map_span,
      ← Submodule.span_span_of_tower B (FractionRing B)]
  exact (Submodule.rank_span_eq_rank_of_linearIndepOn _
    (fun _ _ => (LinearIndependent.iff_fractionRing B (FractionRing B)).mp)).symm

theorem bracketRank_values [Finite ι] (D E : Derivation k B B) (g : ι → B)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    bracketRank D E = (Matrix.of fun (i : Fin 5) (j : ι) =>
      algebraMap B (FractionRing B) (![D,E,⁅D,E⁆,⁅D,⁅D,E⁆⁆,⁅E,⁅D,E⁆⁆] i (g j))).rank := by
  have hr := rank_values g hg ![D,E,⁅D,E⁆,⁅D,⁅D,E⁆⁆,⁅E,⁅D,E⁆⁆]
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_cons, Matrix.range_cons_cons_empty,
    Set.singleton_union, Set.singleton_union, Set.singleton_union] at hr
  exact hr

theorem minor_vanishes {D E V : Derivation k B B} (h : V ∈ distribution {E, D})
    (x y z : B) :
    Matrix.det !![D x,D y,D z; E x,E y,E z; V x,V y,V z] = 0 := by
  obtain ⟨b, hb, hv⟩ := clearDenominator (by simp) h
  obtain ⟨s, t, he⟩ := Submodule.mem_span_pair.mp hv
  have hh (u : B) : s * E u + t * D u = b * V u := Derivation.congr_fun he u
  refine (mul_eq_zero.mp ?_).resolve_left hb
  simp [Matrix.det_fin_three, -mul_eq_zero]
  linear_combination (D z * E y - D y * E z) * hh x +
    (D x * E z - D z * E x) * hh y + (D y * E x - D x * E y) * hh z

theorem pivot {D E : Derivation k B B} (hd : D ≠ 0) (he : E ≠ 0)
    (hne : constants D ≠ constants E)
    (g : ι → B) (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    ∃ i j, D (g i) * E (g j) - E (g i) * D (g j) ≠ 0 := by
  have hi : ∃ i, D (g i) ≠ 0 := by
    by_contra! h
    apply hd
    apply Derivation.ext_of_adjoin_eq_top _ hg
    rintro _ ⟨i, rfl⟩
    exact h i
  obtain ⟨i, hi⟩ := hi
  by_contra! h
  have hh : D (g i) • E = E (g i) • D := by
    apply Derivation.ext_of_adjoin_eq_top _ hg
    rintro _ ⟨j, rfl⟩
    exact sub_eq_zero.mp (h i j)
  apply head_outside (V := E) (v := ![D]) (distinct_independent hd he hne)
  apply distribution_of_smul hi
  rw [hh, Matrix.range_cons_empty]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

theorem distribution_of_minors {D E V : Derivation k B B} (hd : D ≠ 0) (he : E ≠ 0)
    (hne : constants D ≠ constants E)
    (g : ι → B) (hg : Algebra.adjoin k (Set.range g) = ⊤)
    (h : ∀ i j l, Matrix.det
      !![D (g i), D (g j), D (g l); E (g i), E (g j), E (g l);
         V (g i), V (g j), V (g l)] = 0) :
    V ∈ distribution {E, D} := by
  obtain ⟨i, j, hij⟩ := pivot hd he hne g hg
  apply distribution_of_smul hij
  refine Submodule.mem_span_pair.mpr
    ⟨D (g i) * V (g j) - D (g j) * V (g i),
     V (g i) * E (g j) - V (g j) * E (g i), ?_⟩
  apply Derivation.ext_of_adjoin_eq_top _ hg
  rintro _ ⟨l, rfl⟩
  have hh := h i j l
  simp [Matrix.det_fin_three] at hh
  simp only [add_apply, smul_apply, smul_eq_mul]
  linear_combination -hh

section
variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
  [UniqueFactorizationMonoid B] [Algebra k B]

/-- The rank formula on any finite algebra generating family. -/
theorem matrixRank (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (hdeg : Algebra.trdeg k B = 4) {ι : Type u} [Finite ι] (g : ι → B)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    Algebra.trdeg k (common D E) +
      (Matrix.of fun (i : Fin 5) (j : ι) => algebraMap B (FractionRing B)
        (![D,E,⁅D,E⁆,⁅D,⁅D,E⁆⁆,⁅E,⁅D,E⁆⁆] i (g j))).rank = 4 := by
  rw [← bracketRank_values D E g hg]
  exact commonRank D E hnD hnE hd he hne hdeg

/-- All order-three minors vanish exactly when a common pair exists. -/
theorem commonPairMinors (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (hdeg : Algebra.trdeg k B = 4) {ι : Type u} (g : ι → B)
    (hg : Algebra.adjoin k (Set.range g) = ⊤) :
    (∀ i j l, Matrix.det
      !![D (g i), D (g j), D (g l); E (g i), E (g j), E (g l);
         ⁅D,E⁆ (g i), ⁅D,E⁆ (g j), ⁅D,E⁆ (g l)] = 0) ↔
      ∃ x : Fin 2 → common D E, AlgebraicIndependent k x := by
  rw [← commonPair D E hnD hnE hd he hne hdeg, dependentBracket_iff hd he hne]
  exact ⟨distribution_of_minors hd he hne g hg, fun h i j l => minor_vanishes h _ _ _⟩

end
end KorasRussell.LND
