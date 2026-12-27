module

public import KorasRussell.CyclicCovers.Splitting.ScalarDivisors
public import KorasRussell.CyclicCovers.Splitting.Bound

/-!
# The exact generic unit lattice

A maximal system of split divisors is finite by the rank bound. On the
generic curve their components give multiplicative coordinates for the
unit group, with one relation per divisor and no others.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]

/-- A bound on the number of excess factors in every finite family
gives a finite set of representatives of all split divisors. -/
theorem finite_split_system (C : T → ℕ) (n : ℕ)
    (hbound : ∀ S : Finset T, (∀ a ∈ S, Prime a) →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬Associated a b) → (∑ a ∈ S, (C a - 1)) < n) :
    ∃ S : Finset T, (∀ f ∈ S, Prime f ∧ 1 < C f) ∧
      (∀ f ∈ S, ∀ r ∈ S, f ≠ r → ¬Associated f r) ∧
      (∀ f : T, Prime f → 1 < C f → ∃ r ∈ S, Associated f r) := by
  classical
  let Good (S : Finset T) := (∀ f ∈ S, Prime f ∧ 1 < C f) ∧
    (∀ f ∈ S, ∀ r ∈ S, f ≠ r → ¬Associated f r)
  let N (S : Finset T) := ∑ a ∈ S, (C a - 1)
  let P (m : ℕ) := ∃ S, Good S ∧ N S = m
  have h0 : P 0 := ⟨∅, by simp [Good], by simp [N]⟩
  obtain ⟨S, hS, he⟩ := Nat.findGreatest_spec (Nat.zero_le n) h0
  refine ⟨S, hS.1, hS.2, fun f hf hC ↦ ?_⟩
  by_contra! h
  have hnot : f ∉ S := fun hf' ↦ h f hf' (Associated.refl _)
  have hg : Good (insert f S) := by
    constructor
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact ⟨hf, hC⟩
      · exact hS.1 _ ha
    intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hne rfl).elim
      · exact h b hb'
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · exact fun hz ↦ h a ha' hz.symm
    · exact hS.2 a ha' b hb' hne
  have hb : N (insert f S) ≤ n := (hbound _ (fun a ha ↦ (hg.1 a ha).1) hg.2).le
  have hmax := Nat.le_findGreatest hb (show P (N (insert f S)) from ⟨_,hg,rfl⟩)
  have hN : N (insert f S) = C f - 1 + N S := Finset.sum_insert hnot
  omega

/-- Finitely many vertical primes split, and their excess components
freely generate the generic unit group modulo scalars. -/
theorem unit_lattice (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree) :
    ∃ S : Finset T,
      (∀ f ∈ S, Prime f ∧ 1 < fibreCount Q g f) ∧
      (∀ f ∈ S, ∀ r ∈ S, f ≠ r → ¬Associated f r) ∧
      (∀ f : T, Prime f → 1 < fibreCount Q g f → ∃ r ∈ S, Associated f r) ∧
      let n := ∑ f ∈ S, (fibreCount Q g f - 1)
      n < branchCount Q g ∧
      ∃ φ : ((FractionRing T)ˣ × Multiplicative (Fin n → ℤ)) ≃* (GenericCover Q g)ˣ,
        ∀ c : (FractionRing T)ˣ,
          (φ (c, 1)).val = algebraMap (FractionRing T) (GenericCover Q g) c := by
  have hbound (S : Finset T) (hs : ∀ a ∈ S, Prime a)
      (hpw : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬Associated a b) :
      (∑ a ∈ S, (fibreCount Q g a - 1)) < branchCount Q g := by
    rw [← Finset.sum_coe_sort]
    exact splitting_bound p q d k hp hc hd e g Q he hg hQ (fun i : S ↦ i.val)
      (fun i ↦ hs _ i.property)
      (fun i j h ↦ hpw _ i.property _ j.property (fun he ↦ h (Subtype.ext he)))
  obtain ⟨S, hs, hpw, hfull⟩ := finite_split_system _ _ hbound
  refine ⟨S, hs, hpw, hfull, hbound S (fun a ha ↦ (hs a ha).1) hpw, ?_⟩
  have := (coefficient_properties p q d k hp hc hd e).1
  have := generic_nontrivial Q g hQ
  let f : S → T := Subtype.val
  have hpr (i : S) : Prime (f i) := (hs _ i.property).1
  have hpw' : ∀ i j, i ≠ j → ¬Associated (f i) (f j) :=
    fun i j h ↦ hpw _ i.property _ j.property (fun he ↦ h (Subtype.ext he))
  have hcomplete : ∀ a : T, Prime a → 1 < fibreCount Q g a → ∃ i : S, Associated a (f i) := by
    intro a ha hcount
    obtain ⟨r, hr, h⟩ := hfull a ha hcount
    exact ⟨⟨r,hr⟩,h⟩
  let β (i : S) := ↥(components (Q.map (algebraMap K T[X]) - C g) (C (f i)))
  have hfin : ∀ i, Finite (β i) := fun i ↦ (component_count_pos g Q hQ (hpr i)).1
  let : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite _
  have hne : ∀ i, Nonempty (β i) :=
    fun i ↦ (Nat.card_pos_iff.mp (component_count_pos g Q hQ (hpr i)).2).1
  let b (i : S) := Classical.choice (hne i)
  let D (i : S) := Classical.choice (vertical_factors p q d k hp hc hd e g Q he hg hQ (f i) (hpr i))
  let := Fintype.ofFinite (Excess β b)
  obtain ⟨v, hv, hi⟩ := vertical_units p q d k hp hc hd e g Q he hg hQ f hpr hpw' D b
  have hgen := generic_generation hp hc hd e he hg hQ f hpr hcomplete D b v hv
  apply unit_coordinates _ (algebraMap (FractionRing T) (GenericCover Q g)).injective hi hgen
  rw [← Nat.card_eq_fintype_card, card_excess]
  exact Finset.sum_coe_sort S (fun f ↦ fibreCount Q g f - 1)

end KorasRussell.PolynomialCover.Splitting
