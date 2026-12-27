module

public import KorasRussell.Cylinders.Linear.PrimitiveRestriction
public import KorasRussell.Derivations.Transcendence
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.Tactic.NormNum

/-!
# Algebraic dependence on the chosen surface

A nonzero prime quotient of a domain of transcendence degree three has
transcendence degree at most two. Two invariants of a nonzero derivation
on this quotient are dependent, with the first transcendental when it
takes every scalar value.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Cylinders.Linear

universe u

variable {k T S : Type u} [Field k] [CommRing T] [CommRing S] [Algebra k T] [Algebra k S]

open MvPolynomial in
private theorem drop_one [IsDomain T] [IsDomain S] (π : T →ₐ[k] S) (hπ : Function.Surjective π)
    {f : T} (hf : f ≠ 0) (hz : π f = 0) :
    Algebra.trdeg k S + 1 ≤ Algebra.trdeg k T := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k S
  choose x hx using fun i : s => hπ i.val
  have hu : AlgebraicIndependent k (π ∘ x) := by
    rw [show (π ∘ x) = Subtype.val from funext hx]
    exact hs.1
  have hi := AlgebraicIndependent.of_comp π hu
  let R := Algebra.adjoin k (Set.range x)
  have he : Algebra.trdeg k R = Algebra.trdeg k S := by
    rw [← hs.cardinalMk_eq_trdeg, ← hi.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain,
      Cardinal.lift_id]
  have hmk : π.comp (aeval x) = aeval (π ∘ x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    rfl
  have hlt : 1 ≤ Algebra.trdeg R T := by
    rw [Cardinal.one_le_iff_ne_zero, Ne, trdeg_eq_zero_iff]
    intro h
    obtain ⟨c, hc, hdiv⟩ := (h.isAlgebraic f).exists_ne_zero_dvd
      (mem_nonZeroDivisors_of_ne_zero hf)
    obtain ⟨P, rfl⟩ := hi.aevalEquiv.surjective c
    have hd := _root_.map_dvd π hdiv
    rw [hz, zero_dvd_iff] at hd
    change (π.comp (aeval x)) P = 0 at hd
    rw [hmk] at hd
    have hp : P = 0 := hu (hd.trans (map_zero _).symm)
    exact hc (by rw [hp, map_zero])
  rw [← trdeg_add_eq k R (A := T), he]
  exact add_le_add_right hlt _

theorem surface_trdeg [IsDomain T] (ht : Algebra.trdeg k T = 3) {f : T} (hf : Prime f) :
    Algebra.trdeg k (Surface f) ≤ 2 := by
  have : IsDomain (Surface f) := surface_domain hf
  have h := drop_one (reduceAt k f) (reduceAt_surjective f) hf.ne_zero
    (reduceAt_zero.mpr (dvd_refl _))
  apply (Cardinal.add_nat_le_add_nat_iff 1).mp
  rw [Nat.cast_one, show (2 + 1 : Cardinal) = 3 by norm_num]
  exact h.trans_eq ht

open Polynomial in
theorem scalar_of_algebraic [IsDomain S] [IsAlgClosed k]
    {b : S} (hb : IsAlgebraic k b) : ∃ α : k, algebraMap k S α = b := by
  have hi := hb.isIntegral
  have hm := minpoly.monic hi
  have hd := IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hi)
  have he : aeval b (minpoly k b) = 0 := minpoly.aeval k b
  rw [eq_X_add_C_of_degree_eq_one hd, hm.leadingCoeff, C_1, one_mul, map_add, aeval_X,
    aeval_C, add_eq_zero_iff_eq_neg] at he
  exact ⟨-(minpoly k b).coeff 0, by rw [map_neg]; exact he.symm⟩

theorem dependence [IsDomain S] [CharZero k] (ht : Algebra.trdeg k S ≤ 2)
    {b g : S} (hb : Transcendental k b) (D : Derivation k S S) (hne : D ≠ 0)
    (h₁ : D b = 0) (h₂ : D g = 0) : IsAlgebraic (Algebra.adjoin k {b}) g := by
  let R := Algebra.adjoin k {b}
  have hR : 1 ≤ Algebra.trdeg k R := by
    rw [Cardinal.one_le_iff_ne_zero, Ne, trdeg_eq_zero_iff]
    intro h
    let y : R := ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩
    exact hb ((h.isAlgebraic y).algHom R.val)
  have hS : Algebra.trdeg R S ≤ 1 := by
    have hu := (add_le_add_left hR (Algebra.trdeg R S)).trans_eq (trdeg_add_eq k R)
    have hh := hu.trans ht
    rw [add_comm] at hh
    apply (Cardinal.add_nat_le_add_nat_iff 1).mp
    rw [Nat.cast_one, show (1+1 : Cardinal) = 2 by norm_num]
    exact hh
  by_contra h
  have hi : AlgebraicIndependent R (fun _ : ULift.{u} Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr h
  have hbase := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hS)
  apply hne
  apply LND.kills_of_basis D _ hbase (fun _ => h₂)
  apply Algebra.adjoin_le
  rintro t ht
  rw [Set.mem_singleton_iff.mp ht]
  exact h₁

variable {N : Type*} [CommRing N] [Algebra k N]
variable {ρ : Polynomial T →ₐ[k] N} {a b f g : T} {l : N}

theorem Column.algebraic [IsAlgClosed k] [CharZero k] [IsDomain T]
    [UniqueFactorizationMonoid T] (hf : Column ρ a b l f)
    (h : Exceptional ρ (linear a b) l) (ha : a ≠ 0) (ho : HasFibres k N (linear a b))
    (ht : Algebra.trdeg k T = 3) (hg : g ∣ a)
    {D : Derivation k T T} (hn : LND.LocallyNilpotent D) (hne : D ≠ 0) (hfix : D a = 0) :
    IsAlgebraic (Algebra.adjoin k {reduceAt k f b}) (reduceAt k f g) := by
  have : IsDomain (Surface f) := surface_domain hf.prime
  have hb : Transcendental k (reduceAt k f b) := by
    intro halg
    obtain ⟨α,hα⟩ := scalar_of_algebraic halg
    exact hf.nonscalar h ha ho α hα.symm
  obtain ⟨E, _, hE, h₁, h₂⟩ := hf.surface_derivation ha hg hn hne hfix
  exact dependence (surface_trdeg ht hf.prime) hb E hE h₁ h₂

end KorasRussell.Cylinders.Linear
