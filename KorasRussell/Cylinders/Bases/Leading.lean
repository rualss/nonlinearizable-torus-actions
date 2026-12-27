module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# Leading parts for a lexicographic filtration

An upper bound on the bidegree comes with a specified homogeneous component.
That component is allowed to be zero. In particular one can keep the same
shift bound through arbitrarily many iterates of a derivation.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open Finsupp (weight weight_sub_single_add)

namespace KorasRussell.Bases

abbrev Weight := ℤ ×ₗ ℤ

variable {k σ : Type*} [CommRing k]

/-- Every monomial of f has weight at most r, and the component of weight r is g. -/
structure Leading (w : σ → Weight) (r : Weight) (f g : MvPolynomial σ k) : Prop where
  bound : ∀ i ∈ f.support, weight w i ≤ r
  homogeneous : IsWeightedHomogeneous w g r
  agree : ∀ i, weight w i = r → f.coeff i = g.coeff i

namespace Leading

variable {w : σ → Weight} {r s : Weight} {f g h l : MvPolynomial σ k}

theorem self (hf : IsWeightedHomogeneous w f r) : Leading w r f f :=
  ⟨fun _ hi => le_of_eq (hf (mem_support_iff.mp hi)), hf, fun _ _ => rfl⟩

theorem zero : Leading w r (0 : MvPolynomial σ k) 0 :=
  self (isWeightedHomogeneous_zero _ _ _)

theorem of_bound (hb : ∀ i ∈ f.support, weight w i ≤ r) :
    Leading w r f (weightedHomogeneousComponent w r f) := by
  refine ⟨hb, weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun i hi => ?_⟩
  rw [coeff_weightedHomogeneousComponent, ite_eq_left hi]

theorem component (hf : Leading w r f g) : weightedHomogeneousComponent w r f = g := by
  ext i
  rw [coeff_weightedHomogeneousComponent]
  split_ifs with hi
  · exact hf.agree i hi
  · exact (hf.homogeneous.coeff_eq_zero i hi).symm

theorem subset (hf : Leading w r f g) : g.support ⊆ f.support := by
  intro i hi
  rw [mem_support_iff, hf.agree i (hf.homogeneous (mem_support_iff.mp hi))]
  exact mem_support_iff.mp hi

theorem exists_nonzero (w : σ → Weight) (hf : f ≠ 0) :
    ∃ (r : Weight) (g : MvPolynomial σ k), Leading w r f g ∧ g ≠ 0 := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image f.support (weight w) (support_nonempty.mpr hf)
  refine ⟨_, _, of_bound hmax, ne_zero_iff.mpr ⟨i, ?_⟩⟩
  rw [coeff_weightedHomogeneousComponent, ite_eq_left rfl]
  exact mem_support_iff.mp hi

theorem le (hf : Leading w r f g) (hg : g ≠ 0) (hh : Leading w s f h) : r ≤ s := by
  obtain ⟨i, hi⟩ := support_nonempty.mpr hg
  rw [← hf.homogeneous (mem_support_iff.mp hi)]
  exact hh.bound i (hf.subset hi)

theorem weaken (hf : Leading w r f g) (h : r < s) : Leading w s f 0 := by
  refine ⟨fun i hi => (hf.bound i hi).trans h.le, isWeightedHomogeneous_zero _ _ _,
    fun i hi => ?_⟩
  change f.coeff i = 0
  by_contra hn
  exact h.not_ge (hi ▸ hf.bound i (mem_support_iff.mpr hn))

theorem add (hf : Leading w r f g) (hh : Leading w r h l) : Leading w r (f+h) (g+l) := by
  classical
  refine ⟨fun i hi => ?_, hf.homogeneous.add hh.homogeneous, fun i hi => ?_⟩
  · exact (Finset.mem_union.mp (support_add hi)).elim (hf.bound i) (hh.bound i)
  · exact congrArg₂ (· + ·) (hf.agree i hi) (hh.agree i hi)

theorem sum {ι : Type*} {u : Finset ι} {f g : ι → MvPolynomial σ k}
    (h : ∀ i ∈ u, Leading w r (f i) (g i)) :
    Leading w r (∑ i ∈ u, f i) (∑ i ∈ u, g i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (k := k) (w := w) (r := r))
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mul (hf : Leading w r f g) (hh : Leading w s h l) :
    Leading w (r+s) (f*h) (g*l) := by
  classical
  refine ⟨fun i hi => ?_, hf.homogeneous.mul hh.homogeneous, fun i hi => ?_⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp (support_mul f h hi)
    rw [map_add]
    exact add_le_add (hf.bound a ha) (hh.bound b hb)
  · rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro ab hab
    have he : weight w ab.1 + weight w ab.2 = r+s := by
      rw [← map_add, Finset.mem_antidiagonal.mp hab, hi]
    by_cases h₁ : weight w ab.1 = r
    · have h₂ : weight w ab.2 = s := add_left_cancel (h₁ ▸ he)
      rw [hf.agree _ h₁, hh.agree _ h₂]
    rw [hf.homogeneous.coeff_eq_zero _ h₁, zero_mul]
    by_contra hn
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    have hl := lt_of_le_of_ne (hf.bound _ (mem_support_iff.mpr ha)) h₁
    exact (add_lt_add_of_lt_of_le hl (hh.bound _ (mem_support_iff.mpr hb))).ne he

/-- An initial part of a multiple of f is a multiple of its nonzero initial form. -/
theorem dvd [IsDomain k] (hf : Leading w r f g) (hg : g ≠ 0)
    (hh : Leading w s h l) (hd : f ∣ h) : g ∣ l := by
  obtain ⟨b, rfl⟩ := hd
  by_cases hl : l = 0
  · exact hl.symm ▸ dvd_zero _
  have hb : b ≠ 0 := by
    intro h
    apply hl
    rw [← hh.component, h, mul_zero, map_zero]
  obtain ⟨t, c, hbc, hc⟩ := exists_nonzero w hb
  have H := hf.mul hbc
  have he := le_antisymm (hh.le hl H) (H.le (mul_ne_zero hg hc) hh)
  subst s
  rw [← hh.component, H.component]
  exact dvd_mul_right _ _

section Derivations

variable {v u : σ → MvPolynomial σ k}

private theorem monomial_derivative (hv : ∀ i, Leading w (w i+s) (v i) (u i))
    (i : σ →₀ ℕ) (c : k) :
    Leading w (weight w i+s) (mkDerivation k v (monomial i c))
      (mkDerivation k u (monomial i c)) := by
  classical
  rw [mkDerivation_monomial, mkDerivation_monomial, ← C_mul', ← C_mul']
  rw [← zero_add (weight w i+s)]
  apply (self (isWeightedHomogeneous_C _ c)).mul
  apply sum
  intro j hj
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have h := (self (isWeightedHomogeneous_monomial w (i - Finsupp.single j 1)
    (i j : k) rfl)).mul (hv j)
  rwa [← add_assoc, weight_sub_single_add (Finsupp.mem_support_iff.mp hj)] at h

theorem derivative (hf : Leading w r f g) (hv : ∀ i, Leading w (w i+s) (v i) (u i)) :
    Leading w (r+s) (mkDerivation k v f) (mkDerivation k u g) := by
  classical
  have h : Leading w (r+s)
      (∑ i ∈ f.support, mkDerivation k v (monomial i (f.coeff i)))
      (∑ i ∈ f.support, mkDerivation k u
        (if weight w i = r then monomial i (f.coeff i) else 0)) := by
    apply sum
    intro i hi
    have h := monomial_derivative hv i (f.coeff i)
    split_ifs with he
    · rwa [he] at h
    · rw [map_zero]
      exact h.weaken (add_lt_add_left (lt_of_le_of_ne (hf.bound i hi) he) _)
  rw [← map_sum, support_sum_monomial_coeff, ← map_sum, ← Finset.sum_filter,
    ← weightedHomogeneousComponent_apply, hf.component] at h
  exact h

theorem iterate (hf : Leading w r f g) (hv : ∀ i, Leading w (w i+s) (v i) (u i))
    (n : ℕ) : Leading w (r + n • s) ((mkDerivation k v)^[n] f) ((mkDerivation k u)^[n] g) := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', succ_nsmul, ← add_assoc]
    exact ih.derivative hv

/-- Maximize the shift over the finite supports of the generator images. -/
theorem exists_shift [Fintype σ] (w : σ → Weight) (v : σ → MvPolynomial σ k)
    (hne : ∃ i, v i ≠ 0) :
    ∃ (s : Weight) (u : σ → MvPolynomial σ k),
      (∀ i, Leading w (w i+s) (v i) (u i)) ∧ ∃ i, u i ≠ 0 := by
  classical
  let A := Finset.univ.sigma (fun i => (v i).support)
  have ha : A.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    obtain ⟨j, hj⟩ := support_nonempty.mpr hi
    exact ⟨⟨i,j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨⟨i,j⟩, hij, hmax⟩ := Finset.exists_max_image A
    (fun z => weight w z.2 - w z.1) ha
  let s := weight w j - w i
  have hb (a : σ) (b : σ →₀ ℕ) (hb : b ∈ (v a).support) : weight w b ≤ w a + s := by
    rw [add_comm]
    exact sub_le_iff_le_add.mp (hmax ⟨a,b⟩ (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hb⟩))
  refine ⟨s, fun a => weightedHomogeneousComponent w (w a+s) (v a),
    fun a => of_bound (hb a), i, ne_zero_iff.mpr ⟨j, ?_⟩⟩
  rw [coeff_weightedHomogeneousComponent, ite_eq_left (show weight w j = w i+s by
    rw [add_comm]; exact (sub_add_cancel _ _).symm)]
  exact mem_support_iff.mp (Finset.mem_sigma.mp hij).2

end Derivations
end Leading
end KorasRussell.Bases
