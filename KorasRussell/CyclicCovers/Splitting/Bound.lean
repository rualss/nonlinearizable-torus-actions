module

public import KorasRussell.CyclicCovers.Splitting.Generic

/-!
# The bound on excess vertical components

Each vertical fibre contributes its distinct prime components with one
component omitted. The resulting units on the generic curve are independent
modulo constants. The weighted estimate bounds their total number.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {K T ι : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]

/-- Independently of the chosen reference component, all other
components of the chosen vertical fibres give independent generic units. -/
theorem vertical_units (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)
    (f : ι → T) (hpr : ∀ i, Prime (f i)) (hpw : ∀ i j, i ≠ j → ¬Associated (f i) (f j))
    {β : ι → Type*} (D : ∀ i, Vertical (algebraMap T (Pullback Q g)) (f i) (β i))
    (b : ∀ i, β i) [Fintype (Excess β b)] :
    ∃ v : Excess β b → (GenericCover Q g)ˣ,
      (∀ j, genericMap Q g (component D b j) = v j) ∧
      IndependentUnits (L := FractionRing T) v := by
  obtain ⟨hdom, hfac, _⟩ := coefficient_properties p q d k hp hc hd e
  obtain ⟨hdom', hfac', _⟩ := pullback_of_equiv p q d k e he Q hp hc hd (ne_zero_of_natDegree_gt hQ)
  have := generic_nontrivial Q g hQ
  have hunit (j : Excess β b) : IsUnit (genericMap Q g (component D b j)) :=
    genericMap_unit Q g (hpr j.1).ne_zero (((D j.1).contraction j.2.val _).mpr dvd_rfl)
  let v (j : Excess β b) := (hunit j).unit
  have hv : ∀ j, genericMap Q g (component D b j) = v j := fun j ↦ (hunit j).unit_spec.symm
  have hs (i : ι) := (reduced_vertical p q d k hp hc hd e g Q he hg hQ (f i) (hpr i)).1
  exact ⟨v, hv, independent_components D b hpr hpw (scalarMap_injective Q g hQ) hs
    (genericMap Q g) (genericMap_injective Q g hQ) (genericMap_scalar Q g) v hv⟩

/-- For every finite family of pairwise nonassociated prime divisors,
the sum of the excess component counts is at most the number of factors
of the binomial at infinity minus one. -/
theorem splitting_bound [Fintype ι] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)
    (f : ι → T) (hpr : ∀ i, Prime (f i)) (hpw : ∀ i j, i ≠ j → ¬Associated (f i) (f j)) :
    (∑ i, (fibreCount Q g (f i) - 1)) < branchCount Q g := by
  have := (coefficient_properties p q d k hp hc hd e).1
  have : CharZero (FractionRing T) :=
    (RingHom.charZero_iff (algebraMap K (FractionRing T)).injective).mp inferInstance
  let β (i : ι) := ↥(components (Q.map (algebraMap K T[X]) - C g) (C (f i)))
  have hfin : ∀ i, Finite (β i) := fun i ↦ (component_count_pos g Q hQ (hpr i)).1
  have hne : ∀ i, Nonempty (β i) := fun i ↦
    Nat.card_pos_iff.mp (component_count_pos g Q hQ (hpr i)).2 |>.1
  let b (i : ι) := Classical.choice (hne i)
  let D (i : ι) := Classical.choice (vertical_factors p q d k hp hc hd e g Q he hg hQ (f i) (hpr i))
  let := Fintype.ofFinite (Excess β b)
  obtain ⟨v, _, hv⟩ := vertical_units p q d k hp hc hd e g Q he hg hQ f hpr hpw D b
  rw [branchCount_eq Q g hQ]
  have hu := unit_rank_bound (Q.map (algebraMap K (FractionRing T)))
    (g.map (algebraMap T (FractionRing T))) (by rwa [natDegree_map])
    (by rwa [natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]) v hv
  rw [← Nat.card_eq_fintype_card, card_excess] at hu
  exact hu

end KorasRussell.PolynomialCover.Splitting
