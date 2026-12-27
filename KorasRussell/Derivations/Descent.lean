module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
public import KorasRussell.Derivations.Flow
public import KorasRussell.Derivations.OrderedWords

/-!
# Descent of relations to the common kernel

A relation on all derivatives remains one after differentiating its coefficients.
Passing to a primitive relation of minimal support turns this into a common
invariant relation, using the logarithmic derivative lemma.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
variable {ι : Type*} [Fintype ι] {x c : ι → B}
variable {S : Set (Derivation k B B)} {D E : Derivation k B B}

omit [CharZero k] [IsDomain B] in
theorem WordRelation.diff (hc : WordRelation S x c) (hD : D ∈ S) :
    WordRelation S x (D ∘ c) := by
  intro w hw
  have hd := congrArg D (hc w hw)
  have he := hc (D :: w) (List.forall_mem_cons.mpr ⟨hD, hw⟩)
  have h : D (moment x c w) = moment x c (D :: w) + moment x (D ∘ c) w := by
    simp only [moment, map_sum, word_cons, Derivation.leibniz, Function.comp_apply,
      smul_eq_mul, ← Finset.sum_add_distrib]
    exact Fintype.sum_congr _ _ fun i => by ring
  rw [h, he, zero_add, map_zero] at hd
  exact hd

omit [CharZero k] [IsDomain B] in
theorem WordRelation.cancel (hc : WordRelation S x c) (hD : D ∈ S) (i : ι) :
    WordRelation S x (fun j => c i * D (c j) - D (c i) * c j) := by
  intro w hw
  have h : moment x (fun j => c i * D (c j) - D (c i) * c j) w =
      c i * moment x (D ∘ c) w - D (c i) * moment x c w := by
    simp only [moment, Function.comp_apply, Finset.mul_sum, sub_mul, mul_assoc,
      Finset.sum_sub_distrib]
  rw [h, hc.diff hD w hw, hc w hw, mul_zero, mul_zero, sub_zero]

/-- Number of nonzero coefficients of a relation. -/
def weight (c : ι → B) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => c i ≠ 0).card

omit [CharZero k] [IsDomain B] in
theorem weight_drop (D : Derivation k B B) (c : ι → B) {i : ι} (hi : c i ≠ 0) :
    weight (fun j => c i * D (c j) - D (c i) * c j) < weight c := by
  classical
  apply Finset.card_lt_card
  have hsub : (Finset.univ.filter fun j => c i * D (c j) - D (c i) * c j ≠ 0) ⊆
      (Finset.univ.filter fun j => c j ≠ 0) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
    exact (Finset.mem_filter.mp hj).2 (by rw [he, map_zero, mul_zero, mul_zero, sub_zero])
  exact (Finset.ssubset_iff_of_subset hsub).mpr ⟨i, by simp [hi], by simp [mul_comm]⟩

omit [CharZero k] in
theorem WordRelation.primitive [NormalizedGCDMonoid B] (hc : WordRelation S x c)
    (hne : c ≠ 0) : ∃ b : ι → B, WordRelation S x b ∧ b ≠ 0 ∧
      weight b = weight c ∧ Finset.univ.gcd b = 1 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  change c i ≠ 0 at hi
  obtain ⟨b, hb, hg⟩ := Finset.extract_gcd c ⟨i, Finset.mem_univ i⟩
  let a := Finset.univ.gcd c
  have ha : a ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨i, Finset.mem_univ i, hi⟩
  have he (j : ι) : c j = a * b j := hb _ (Finset.mem_univ _)
  have hiff (j : ι) : c j ≠ 0 ↔ b j ≠ 0 := by rw [he]; simp [ha]
  refine ⟨b, ?_, Function.ne_iff.mpr ⟨i, (hiff i).mp hi⟩, ?_, hg⟩
  · intro w hw
    have hh := hc w hw
    have heq : moment x c w = a * moment x b w := by
      simp only [moment, he, Finset.mul_sum, mul_assoc]
    rw [heq] at hh
    exact (mul_eq_zero.mp hh).resolve_left ha
  · simp only [weight, hiff]

theorem primitive_constant [NormalizedGCDMonoid B] (hn : LocallyNilpotent D)
    (hc : WordRelation S x c) (hD : D ∈ S)
    (hmin : ∀ b : ι → B, WordRelation S x b → b ≠ 0 → weight c ≤ weight b)
    (hprim : Finset.univ.gcd c = 1) (i : ι) : D (c i) = 0 := by
  by_cases hi : c i = 0
  · rw [hi, map_zero]
  let b := fun j => c i * D (c j) - D (c i) * c j
  have hb : b = 0 := by
    by_contra hb
    exact (weight_drop D c hi).not_ge (hmin b (hc.cancel hD i) hb)
  apply noLogDerivative D hn
  have hd : c i ∣ Finset.univ.gcd (fun j => D (c i) * c j) := by
    apply Finset.dvd_gcd
    intro j _
    have hj : c i * D (c j) - D (c i) * c j = 0 := congrFun hb j
    exact ⟨D (c j), (sub_eq_zero.mp hj).symm⟩
  have h := hd.trans (Finset.gcd_mul_left' Finset.univ c (D (c i))).dvd
  rwa [hprim, mul_one] at h

/-- A nonzero relation among all words forces a linear dependence over the
simultaneous kernel of any pair of locally nilpotent fields in the distribution. -/
theorem wordRelation_zero [UniqueFactorizationMonoid B] (hD : D ∈ S) (hE : E ∈ S)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hx : LinearIndependent (common D E) x) (hc : WordRelation S x c) : c = 0 := by
  classical
  by_contra hne
  let P (n : ℕ) := ∃ b : ι → B, WordRelation S x b ∧ b ≠ 0 ∧ weight b = n
  have he : ∃ n, P n := ⟨_, c, hc, hne, rfl⟩
  let : NormalizedGCDMonoid B := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid B))
  obtain ⟨b, hb, hbne, hw⟩ := Nat.find_spec he
  obtain ⟨a, ha, hane, hwa, hg⟩ := hb.primitive hbne
  have hmin (d : ι → B) (hd : WordRelation S x d) (hne : d ≠ 0) : weight a ≤ weight d := by
    rw [hwa, hw]
    exact Nat.find_min' he ⟨d, hd, hne, rfl⟩
  let r : ι → common D E := fun i =>
    ⟨a i, primitive_constant hnD ha hD hmin hg i, primitive_constant hnE ha hE hmin hg i⟩
  have hr : ∑ i, r i • x i = 0 := ha [] (by simp)
  apply hane
  funext i
  exact congrArg (fun z : common D E => (z : B)) (Fintype.linearIndependent_iff.mp hx r hr i)

end KorasRussell.LND
