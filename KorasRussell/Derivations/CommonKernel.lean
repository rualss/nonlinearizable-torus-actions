module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import KorasRussell.Derivations.Restriction
public import KorasRussell.Derivations.Independence

/-!
# The common subalgebra as a kernel on both sides

In a factorial domain the dependent-bracket condition gives a common
multiplier for all values of the second field on the kernel of the first.
After dividing by that multiplier, the resulting field is locally nilpotent.
The argument needs neither a slice nor a dimension bound.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

universe u

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
  [UniqueFactorizationMonoid B] [Algebra k B]

omit [CharZero k] in
/-- Remove all divisors from a given subalgebra, up to units. -/
theorem primitivePart (A : Subalgebra k B) (x : B) (hx : x ≠ 0) :
    ∃ (g c : B), x = g * c ∧ c ∈ A ∧ g ≠ 0 ∧ c ≠ 0 ∧
        ∀ b : B, b ∈ A → b ∣ g → IsUnit b := by
  let S : Set B := {g | ∃ c : B, c ∈ A ∧ x = g * c}
  obtain ⟨g, ⟨c, hc, he⟩, hm⟩ := wellFounded_dvdNotUnit.has_min S ⟨x, 1, A.one_mem, (mul_one _).symm⟩
  have hn : g * c ≠ 0 := he ▸ hx
  obtain ⟨hg, hc'⟩ := mul_ne_zero_iff.mp hn
  refine ⟨g, c, he, hc, hg, hc', fun b hb hbg => ?_⟩
  obtain ⟨d, hd⟩ := hbg
  by_contra hb'
  refine hm d ⟨b*c, A.mul_mem hb hc, ?_⟩ ⟨?_, b, hb', ?_⟩
  · rw [he, hd, mul_comm b d, mul_assoc]
  · exact right_ne_zero_of_mul (hd ▸ hg)
  · rw [hd, mul_comm]

variable {D E : Derivation k B B}

/-- A reduced fraction annihilated by a locally nilpotent derivation has
invariant numerator and denominator. -/
theorem invariant_reduced (hn : LocallyNilpotent D) {a b d : B} (hd : d ≠ 0)
    (hp : IsRelPrime a b)
    (h : d * a * D (d * b) = d * b * D (d * a)) : D a = 0 ∧ D b = 0 := by
  have he : a * D b = b * D a := by
    rw [D.leibniz, D.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination h
  exact ⟨noLogDerivative D hn _ (hp.dvd_of_dvd_mul_left ⟨_, he.symm⟩),
    noLogDerivative D hn _ (hp.symm.dvd_of_dvd_mul_left ⟨_, he⟩)⟩

theorem invariant_quotient (hn : LocallyNilpotent D) {g x : B} (hg : g ≠ 0)
    (hp : ∀ b : B, b ∈ constants D → b ∣ g → IsUnit b)
    (h : g * D x = x * D g) : ∃ a : constants D, x = g * a := by
  obtain ⟨a, b, d, hr, h₁, h₂⟩ := UniqueFactorizationMonoid.exists_reduced_factors g hg x
  have hd : d ≠ 0 := left_ne_zero_of_mul (h₁.symm ▸ hg)
  obtain ⟨ha, _⟩ := invariant_reduced hn hd hr (by rw [h₁, h₂, h])
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hp a ha ⟨d, h₁.symm.trans (mul_comm _ _)⟩)
  have he : x = g * (u * b) := by
    rw [← h₁, ← h₂, mul_assoc, ← mul_assoc a, hu, one_mul]
  have hc : u * b ∈ constants D := by
    apply mem_constants.mpr
    apply mul_left_cancel₀ (pow_ne_zero 2 hg)
    rw [he, D.leibniz, smul_eq_mul, smul_eq_mul] at h
    linear_combination h
  exact ⟨⟨_, hc⟩, he⟩

omit [CharZero k] [IsDomain B] [UniqueFactorizationMonoid B] in
theorem ratio_identity (h : ⁅D, E⁆ ∈ distribution {E, D}) {a b : B}
    (ha : D a = 0) (hb : D b = 0) :
    E a * D (E b) = E b * D (E a) := by
  have hh : Vanishes {E, D} ![b, a] ![E a, -(E b)] := by
    intro W hW
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
    rcases hW with rfl | rfl <;> simp [test, Fin.sum_univ_two, *]
    ring
  have he := hh.extend h
  simp only [test, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Derivation.commutator_apply, ha, hb, map_zero, sub_zero, neg_mul, ← sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

/-- Under the infinitesimal dependence condition, all values of E on the
kernel of D have a common regular multiplier. -/
theorem commonMultiplier (hnD : LocallyNilpotent D)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (h : ⁅D, E⁆ ∈ distribution {E, D}) :
    ∃ g : B, g ≠ 0 ∧ ∀ b : constants D, ∃ c : constants D, E b = g * c := by
  obtain ⟨a, ha, hea⟩ : ∃ a : B, D a = 0 ∧ E a ≠ 0 := by
    by_contra! h'
    exact constants_incomparable hnD hd he hne (fun x hx => h' x hx)
  obtain ⟨g, c, heq, hc, hg, hc', hp⟩ := primitivePart (constants D) (E a) hea
  refine ⟨g, hg, fun b => invariant_quotient hnD hg hp ?_⟩
  have h₀ := ratio_identity h ha (b := b) b.property
  rw [heq, D.leibniz, show D c = 0 from hc, smul_zero, zero_add, smul_eq_mul] at h₀
  apply mul_left_cancel₀ hc'
  linear_combination h₀

theorem commonKernel (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (h : ⁅D, E⁆ ∈ distribution {E, D}) :
    ∃ (δ : Derivation k (constants D) (constants D)) (g : B), g ≠ 0 ∧
      LocallyNilpotent δ ∧ δ ≠ 0 ∧ (∀ a : constants D, E a = g * δ a) ∧
      (∀ a : constants D, δ a = 0 ↔ (a : B) ∈ common D E) := by
  obtain ⟨g, hg, hm⟩ := commonMultiplier hnD hd he hne h
  obtain ⟨δ, hδ⟩ := restrictMultiple E (constants D) hg hm
  refine ⟨δ, g, hg, locallyNilpotent_restriction hnE _ hg hδ, ?_, hδ, ?_⟩
  · intro hzero
    apply constants_incomparable hnD hd he hne
    intro x hx
    have hh := hδ ⟨x, hx⟩
    rw [hzero, zero_apply, Subalgebra.coe_zero, mul_zero] at hh
    exact hh
  · intro a
    rw [mem_common, hδ, mul_eq_zero, or_iff_right hg, and_iff_right (show D a = 0 from a.property)]
    exact ⟨fun h => by rw [h, Subalgebra.coe_zero], fun h => Subtype.ext h⟩

/-- The common kernel is an honest LND kernel on either side. -/
theorem commonKernels (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (hd : D ≠ 0) (he : E ≠ 0) (hne : constants D ≠ constants E)
    (h : dependentBracket D E) :
    (∃ (δ : Derivation k (constants D) (constants D)) (g : B), g ≠ 0 ∧
      LocallyNilpotent δ ∧ δ ≠ 0 ∧ (∀ a : constants D, E a = g * δ a) ∧
      (∀ a : constants D, δ a = 0 ↔ (a : B) ∈ common D E)) ∧
    (∃ (δ : Derivation k (constants E) (constants E)) (g : B), g ≠ 0 ∧
      LocallyNilpotent δ ∧ δ ≠ 0 ∧ (∀ a : constants E, D a = g * δ a) ∧
      (∀ a : constants E, δ a = 0 ↔ (a : B) ∈ common D E)) := by
  have h₁ := (dependentBracket_iff hd he hne).mp h
  have h₂ : ⁅E, D⁆ ∈ distribution {D, E} := by
    rw [← lie_skew E D, Set.pair_comm D E]
    exact neg_mem_distribution h₁
  refine ⟨commonKernel D E hnD hnE hd he hne h₁, ?_⟩
  rw [show common D E = common E D from inf_comm _ _]
  exact commonKernel E D hnE hnD he hd hne.symm h₂

end KorasRussell.LND
