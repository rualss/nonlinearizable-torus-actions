module

public import KorasRussell.CyclicCovers.Splitting.CyclicCount
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Vertical splitting for all cyclic exponents

A full split above any prime exhausts the rank bound. Applying this
observation to smaller exponents forces the individual divisibilities
and the pairwise coprimality of the component counts.
-/

@[expose] public section

open Polynomial
open KorasRussell.Discriminant (residue)

namespace KorasRussell.PolynomialCover.Splitting

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (m : ℕ) (α : K)
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hm : 0 < m)

include hp hc hd he hg hm in
theorem two_full_splits {f h : T} (hf : Prime f) (hh : Prime h) (hne : ¬Associated f h)
    (hs : ∃ c : (FibreField f)[X], c ^ m = (g - algebraMap K T[X] α).map (residue f))
    (hs' : ∃ c : (FibreField h)[X], c ^ m = (g - algebraMap K T[X] α).map (residue h)) :
    m = 1 := by
  let Q := X ^ m + C α
  have hdeg : Q.natDegree = m := natDegree_X_pow_add_C
  have hQ : 0 < Q.natDegree := hdeg.symm ▸ hm
  have h1 : fibreCount Q g f = m := fully_split hp hc hd e he hg hm α hf hs
  have h2 : fibreCount Q g h = m := fully_split hp hc hd e he hg hm α hh hs'
  have hpr : ∀ i : Fin 2, Prime (![f,h] i) := Fin.forall_fin_two.mpr ⟨hf, hh⟩
  have hpw : ∀ i j : Fin 2, i ≠ j → ¬Associated (![f,h] i) (![f,h] j) := by
    intro i j hi
    fin_cases i <;> fin_cases j
    · exact (hi rfl).elim
    · exact hne
    · exact fun ha ↦ hne ha.symm
    · exact (hi rfl).elim
  have hbound := splitting_bound p q d k hp hc hd e g Q he hg hQ ![f,h] hpr hpw
  rw [Fin.sum_univ_two] at hbound
  change fibreCount Q g f - 1 + (fibreCount Q g h - 1) < branchCount Q g at hbound
  have hle := (branches_at_infinity p q d k hp hc hd e g Q he hg hQ).1
  rw [hdeg] at hle
  have := Nat.le_of_dvd hm (hle.trans (Nat.gcd_dvd_left _ _))
  omega

include hp hc hd he hg hm in
/-- Each component count divides the number of factors at infinity and
counts the largest possible exponent of a power in the reduced fibre.
Different prime divisors give relatively prime counts. -/
theorem cyclic_splitting :
    let Q := X ^ m + C α
    let r : T → ℕ := fibreCount Q g
    (∀ f : T, Prime f →
      r f ∣ branchCount Q g ∧ r f ∣ m ∧
      (∃ c : (FibreField f)[X], c ^ r f =
        (g - algebraMap K T[X] α).map (residue f)) ∧
      ∀ j : ℕ, j ∣ m →
        (∃ c : (FibreField f)[X], c ^ j =
          (g - algebraMap K T[X] α).map (residue f)) → j ∣ r f) ∧
    ∀ f h : T, Prime f → Prime h → ¬Associated f h → Nat.Coprime (r f) (r h) := by
  intro Q r
  have hdeg : Q.natDegree = m := natDegree_X_pow_add_C
  have hQ : 0 < Q.natDegree := hdeg.symm ▸ hm
  constructor
  · intro f hf
    obtain ⟨hr, hroot, hmax⟩ := cyclic_count hp hc hd e he hg hm α hf
    have hr' : 0 < r f := Nat.pos_of_dvd_of_pos hr hm
    obtain ⟨hn, ha⟩ := split_at_infinity hp hc hd e he hg hr' α hf hroot
    have hs := (branches_at_infinity p q d k hp hc hd e g Q he hg hQ).2.2
    exact ⟨hs _ (Nat.dvd_gcd (hdeg.symm ▸ hr) hn) ha, hr, hroot, hmax⟩
  · intro f h hf hh hne
    obtain ⟨hf', hr, _⟩ := cyclic_count hp hc hd e he hg hm α hf
    obtain ⟨_, hs, _⟩ := cyclic_count hp hc hd e he hg hm α hh
    have hgcd : 0 < Nat.gcd (r f) (r h) :=
      Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hf' hm)
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (two_full_splits p q d k hp hc hd e g _ α he hg hgcd hf hh hne
        (power_specializes _ (Nat.gcd_dvd_left _ _) hr)
        (power_specializes _ (Nat.gcd_dvd_right _ _) hs))

include hp hc hd he hg hm in
/-- The product divisibility holds for any finite list of pairwise
nonassociated prime divisors. -/
theorem cyclic_product {ι : Type*} [Fintype ι] (f : ι → T) (hf : ∀ i, Prime (f i))
    (hpw : ∀ i j, i ≠ j → ¬Associated (f i) (f j)) :
    (∏ i, fibreCount (X ^ m + C α) g (f i)) ∣ branchCount (X ^ m + C α) g := by
  obtain ⟨hdiv, hcop⟩ := cyclic_splitting p q d k hp hc hd e g m α he hg hm
  exact Fintype.prod_dvd_of_isRelPrime
    (fun i j h ↦ Nat.coprime_iff_isRelPrime.mp (hcop _ _ (hf i) (hf j) (hpw i j h)))
    (fun i ↦ (hdiv _ (hf i)).1)

end KorasRussell.PolynomialCover.Splitting
