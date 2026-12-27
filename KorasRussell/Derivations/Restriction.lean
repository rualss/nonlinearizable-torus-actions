module

public import KorasRussell.Derivations.Flow
public import KorasRussell.Derivations.LocalSlice
public import KorasRussell.Derivations.Transcendence
public import Mathlib.Tactic.LinearCombination

/-!
# Restricting locally nilpotent derivations

A nonzero locally nilpotent derivation has a local slice. This shows that
two distinct nontrivial kernels are incomparable. If a regular multiple
of a field on a subalgebra agrees with the ambient derivation, nilpotence
descends to that field.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
variable {D E : Derivation k B B}

omit [CharZero k] [IsDomain B] in
theorem exists_localSlice (hn : LocallyNilpotent D) (hne : D ≠ 0) :
    ∃ s, D s ≠ 0 ∧ D (D s) = 0 := by
  obtain ⟨x, hx⟩ : ∃ x, D x ≠ 0 := by
    by_contra! h
    exact hne (Derivation.ext h)
  obtain ⟨n, he⟩ := hn x
  induction n generalizing x with
  | zero => exact (hx (by rw [show x = 0 from he, map_zero])).elim
  | succ n ih =>
    by_cases h : D (D x) = 0
    · exact ⟨x, hx, h⟩
    exact ih _ h (by rwa [Function.iterate_succ_apply] at he)

theorem determined_localSlice (hn : LocallyNilpotent D)
    {s : B} (hs : D s ≠ 0) (hc : D (D s) = 0)
    (h : constants D ≤ constants E) (he : E s = 0) : E = 0 := by
  ext x
  obtain ⟨n, hx⟩ := hn x
  obtain ⟨p, hp⟩ := clearSlice hc hx
  have hh : E (aeval s p) = aeval s (derivative p) * E s :=
    (overSubalgebra E (constants D) h).map_aeval p s
  rw [hp, E.leibniz, E.leibniz_pow, show E (D s) = 0 from h (mem_constants.mpr hc),
    he, mul_zero, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hs)

theorem constants_incomparable (hn : LocallyNilpotent D) (hd : D ≠ 0) (he : E ≠ 0)
    (hne : constants D ≠ constants E) : ¬constants D ≤ constants E := by
  intro h
  obtain ⟨s, hs, hc⟩ := exists_localSlice hn hd
  have hes : E s ≠ 0 := fun h' => he (determined_localSlice hn hs hc h h')
  let V := D s • E - E s • D
  have hv : V = 0 := by
    apply determined_localSlice hn hs hc
    · intro a ha
      change D s * E a - E s * D a = 0
      rw [show E a = 0 from h ha, show D a = 0 from ha, mul_zero, mul_zero, sub_zero]
    · change D s * E s - E s * D s = 0
      rw [mul_comm, sub_self]
  apply hne
  refine le_antisymm h (fun a ha => ?_)
  have h₀ : D s * E a - E s * D a = 0 := Derivation.congr_fun hv a
  rw [show E a = 0 from ha, mul_zero, zero_sub, neg_eq_zero] at h₀
  exact (mul_eq_zero.mp h₀).resolve_left hes

omit [CharZero k] in
/-- A nonzero ambient multiple of a derivation on a subalgebra determines
that derivation uniquely. Here we construct it from the divisibility data. -/
theorem restrictMultiple (E : Derivation k B B) (A : Subalgebra k B)
    {g : B} (hg : g ≠ 0) (h : ∀ a : A, ∃ b : A, E a = g * b) :
    ∃ δ : Derivation k A A, ∀ a : A, E a = g * δ a := by
  choose f hf using h
  have hadd (a b : A) : f (a + b) = f a + f b := by
    apply Subtype.ext
    apply mul_left_cancel₀ hg
    rw [← hf, Subalgebra.coe_add, Subalgebra.coe_add, map_add, mul_add, hf a, hf b]
  have hsmul (c : k) (a : A) : f (c • a) = c • f a := by
    apply Subtype.ext
    apply mul_left_cancel₀ hg
    rw [← hf, Subalgebra.coe_smul, Subalgebra.coe_smul, E.map_smul, hf a, mul_smul_comm]
  let F : A →ₗ[k] A := ⟨⟨f, hadd⟩, hsmul⟩
  have hl (a b : A) : F (a * b) = a • F b + b • F a := by
    change f (a * b) = a * f b + b * f a
    apply Subtype.ext
    apply mul_left_cancel₀ hg
    rw [← hf, Subalgebra.coe_mul, E.leibniz, smul_eq_mul, smul_eq_mul, hf a, hf b,
      Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_mul]
    ring
  exact ⟨Derivation.mk' F hl, hf⟩

theorem locallyNilpotent_restriction (hn : LocallyNilpotent E) (A : Subalgebra k B)
    {δ : Derivation k A A} {g : B} (hg : g ≠ 0) (h : ∀ a : A, E a = g * δ a) :
    LocallyNilpotent δ := by
  intro a
  induction a using WellFounded.induction
    (measure (fun a : A => (hn.flow (a : B)).natDegree)).wf with
  | h a ih =>
    by_cases ha : δ a = 0
    · exact ⟨1, ha⟩
    have he : E a ≠ 0 := by
      rw [h]
      exact mul_ne_zero hg (fun h => ha (Subtype.ext h))
    have hdeg : (hn.flow (δ a : B)).natDegree < (hn.flow (a : B)).natDegree := by
      have hd : hn.flow (δ a : B) ∣ hn.flow (E a) := map_dvd _ ⟨g, by rw [h, mul_comm]⟩
      have hle := natDegree_le_of_dvd hd (hn.flow_eq_zero.not.mpr he)
      rw [← hn.derivative_flow] at hle
      exact hle.trans_lt (natDegree_derivative_lt (hn.natDegree_flow_eq_zero.not.mpr he))
    obtain ⟨n, hn⟩ := ih _ hdeg
    exact ⟨n+1, by rwa [Function.iterate_succ_apply]⟩

end KorasRussell.LND
