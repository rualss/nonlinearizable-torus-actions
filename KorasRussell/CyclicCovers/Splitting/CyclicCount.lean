module

public import KorasRussell.CyclicCovers.Splitting.PowerResidue
public import KorasRussell.CyclicCovers.Splitting.Bound

/-! # The number of components over each divisor in a cyclic cover -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel marked_translate_prime)

namespace KorasRussell.PolynomialCover.Splitting

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    {p q d k : ℕ} (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (e : Base K p q d k ≃ₐ[K] T[X]) {g : T[X]} (he : e (marked K p q d k) = g)
    (hg : 0 < g.natDegree)

include hp hc hd he hg in
theorem cyclic_count {m : ℕ} (hm : 0 < m) (α : K) {f : T} (hf : Prime f) :
    let r := fibreCount (X ^ m + C α) g f
    r ∣ m ∧
      (∃ c : (FibreField f)[X], c ^ r = (g - algebraMap K T[X] α).map (residue f)) ∧
      ∀ j : ℕ, j ∣ m →
        (∃ c : (FibreField f)[X], c ^ j = (g - algebraMap K T[X] α).map (residue f)) → j ∣ r := by
  have := (coefficient_properties p q d k hp hc hd e).1
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  let L := FibreField (C f)
  let κ : K →+* L := (residue (C f)).comp (algebraMap K T[X])
  have : CharZero L := (RingHom.charZero_iff κ.injective).mp inferInstance
  let a := residue (C f) (g - algebraMap K T[X] α)
  have ha : a ≠ 0 := by
    intro hz
    have hh := (residue_kernel hf' _).mp hz
    have hpr := marked_translate_prime p q d k hp hc hd e α
    rw [he] at hpr
    have hle := natDegree_le_of_dvd (hf'.irreducible.dvd_symm hpr.irreducible hh) hf'.ne_zero
    rw [Polynomial.algebraMap_apply, natDegree_sub_C, natDegree_C] at hle
    exact hg.not_ge hle
  have hcount : fibreCount (X ^ m + C α) g f = Nat.card (factors (X ^ m - C a)) := by
    have hpoly : ((X ^ m + C α).map (algebraMap K T[X]) - C g).map (residue (C f)) =
        X ^ m - C a := by
      unfold a
      rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, Polynomial.map_sub,
        Polynomial.map_add, Polynomial.map_pow, map_X, map_C, map_C, _root_.map_sub,
        _root_.map_sub C]
      ring
    exact congrArg (fun U : L[X] ↦ Nat.card (factors U)) hpoly
  rw [hcount]
  obtain ⟨hr, hroot, hmax⟩ := binomial_count κ hm ha
  exact ⟨hr, (residue_power_iff hf _ (Nat.pos_of_dvd_of_pos hr hm)).mp hroot,
    fun j hj h ↦ hmax j hj ((residue_power_iff hf _ (Nat.pos_of_dvd_of_pos hj hm)).mpr h)⟩

omit [CharZero K] [IsAlgClosed K] in
theorem power_specializes {a : T} (g : T[X]) {m j : ℕ} (hj : j ∣ m)
    (h : ∃ c : (FibreField a)[X], c ^ m = g.map (residue a)) :
    ∃ c : (FibreField a)[X], c ^ j = g.map (residue a) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c ^ (m / j), by rw [← pow_mul, Nat.div_mul_cancel hj, hc]⟩

include hp hc hd he hg in
theorem fully_split {m : ℕ} (hm : 0 < m) (α : K) {f : T} (hf : Prime f)
    (h : ∃ c : (FibreField f)[X], c ^ m = (g - algebraMap K T[X] α).map (residue f)) :
    fibreCount (X ^ m + C α) g f = m := by
  obtain ⟨hr, _, hmax⟩ := cyclic_count hp hc hd e he hg hm α hf
  exact Nat.dvd_antisymm hr (hmax _ dvd_rfl h)

include hp hc hd he hg in
theorem split_at_infinity {m : ℕ} (hm : 0 < m) (α : K) {f : T} (hf : Prime f)
    (h : ∃ c : (FibreField f)[X], c ^ m = (g - algebraMap K T[X] α).map (residue f)) :
    m ∣ g.natDegree ∧ ∃ c : T, c ^ m = g.leadingCoeff := by
  let Q := X ^ m + C α
  have hdeg : Q.natDegree = m := natDegree_X_pow_add_C
  have hQ : 0 < Q.natDegree := hdeg.symm ▸ hm
  obtain ⟨hs, hc', _⟩ := branches_at_infinity p q d k hp hc hd e g Q he hg hQ
  rw [hdeg] at hs
  have hle := Nat.le_of_dvd hm (hs.trans (Nat.gcd_dvd_left _ _))
  have hcount : fibreCount Q g f = m := fully_split hp hc hd e he hg hm α hf h
  have hbound := splitting_bound p q d k hp hc hd e g Q he hg hQ (fun _ : Unit ↦ f)
    (fun _ ↦ hf) (fun _ _ h ↦ (h (Subsingleton.elim _ _)).elim)
  simp only [Finset.univ_unique, Finset.sum_singleton, hcount] at hbound
  have heq : branchCount Q g = m := by omega
  rw [heq] at hs hc'
  exact ⟨hs.trans (Nat.gcd_dvd_right _ _), hc'⟩

end KorasRussell.PolynomialCover.Splitting
