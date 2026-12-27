module

public import KorasRussell.CyclicCovers.Splitting.Product
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # The coprime weights give a single degree function -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {T : Type*} [CommRing T] [IsDomain T] {Q g : T[X]} (hQ : 0 < Q.natDegree)
    (hu : IsUnit Q.leadingCoeff)

omit [IsDomain T] in
/-- Coprimality leaves at most one possible exponent in the support of
the leading form of a reduced representative. -/
theorem top_monomial (hc : Nat.Coprime g.natDegree Q.natDegree)
    {x : AdjoinRoot (relation Q g)} (hx : x ≠ 0) :
    ∃ (c : T) (j : ℕ), c ≠ 0 ∧ top hQ hu Q.natDegree g.natDegree x = C c * X ^ j := by
  let F := top hQ hu Q.natDegree g.natDegree x
  have hn : F ≠ 0 := top_ne_zero hQ hu hQ _ hx
  have hdeg : F.natDegree < Q.natDegree := top_degree hQ hu _ _ _
  have hj : F.natDegree ∈ F.support := mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hn)
  refine ⟨F.leadingCoeff, F.natDegree, leadingCoeff_ne_zero.mpr hn, ?_⟩
  ext i
  rw [coeff_C_mul_X_pow]
  by_cases h : i = F.natDegree
  · rw [h, ite_eq_left rfl]
    rfl
  · rw [ite_eq_right h]
    by_contra hn'
    have hi : i ∈ F.support := mem_support_iff.mpr hn'
    have hc' := congruent_support hQ hc.symm
      (F := representative hQ hu x) hi hj
    exact h (hc'.eq_of_lt_of_lt ((le_natDegree_of_ne_zero hn').trans_lt hdeg) hdeg)

variable [DecompositionMonoid T[X]]

theorem binomial_not_dvd_monomial {a b c : T} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {m : ℕ} (hm : 0 < m) (j : ℕ) :
    ¬ (C b * X ^ m - C a) ∣ C c * X ^ j := by
  let E := C b * X ^ m - C a
  have hX : ¬ X ∣ E := by
    intro hd
    have := _root_.map_dvd (evalRingHom 0) hd
    simp [E, zero_pow hm.ne', ha] at this
  have hrel := (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hX).symm
  intro hd
  have hh := natDegree_le_of_dvd (hrel.pow_right.dvd_of_dvd_mul_right hd) (C_ne_zero.mpr hc)
  rw [natDegree_C] at hh
  unfold E at hh
  rw [natDegree_sub_C, natDegree_C_mul_X_pow _ _ hb] at hh
  omega

theorem weight_mul_of_coprime (hg : 0 < g.natDegree)
    (hc : Nat.Coprime g.natDegree Q.natDegree)
    {x y : AdjoinRoot (relation Q g)} (hxy : x * y ≠ 0) :
    weight hQ hu Q.natDegree g.natDegree (x * y) =
      weight hQ hu Q.natDegree g.natDegree x + weight hQ hu Q.natDegree g.natDegree y := by
  refine (weight_product hQ hu hQ hg (Nat.mul_comm _ _) hxy ?_).1
  obtain ⟨a, i, ha, hx⟩ := top_monomial hQ hu hc (left_ne_zero_of_mul hxy)
  obtain ⟨b, j, hb, hy⟩ := top_monomial hQ hu hc (right_ne_zero_of_mul hxy)
  rw [hx, hy, mul_mul_mul_comm, ← _root_.map_mul, ← pow_add]
  exact binomial_not_dvd_monomial (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg))
    hu.ne_zero (mul_ne_zero ha hb) hQ _

include hQ hu in
theorem scalar_factors (hg : 0 < g.natDegree) (hc : Nat.Coprime g.natDegree Q.natDegree)
    {x y : AdjoinRoot (relation Q g)} (hxy : x * y ≠ 0)
    (he : ∃ c : T, x * y = algebraMap T (AdjoinRoot (relation Q g)) c) :
    (∃ a : T, x = algebraMap T (AdjoinRoot (relation Q g)) a) ∧
    (∃ b : T, y = algebraMap T (AdjoinRoot (relation Q g)) b) := by
  rw [← weight_zero_iff hQ hu hQ hg, weight_mul_of_coprime hQ hu hg hc hxy,
    Nat.add_eq_zero_iff, weight_zero_iff hQ hu hQ hg, weight_zero_iff hQ hu hQ hg] at he
  exact he

omit [DecompositionMonoid T[X]] in
theorem coefficient_injective (g : T[X]) (hQ : 0 < Q.natDegree) :
    Function.Injective (algebraMap T (AdjoinRoot (relation Q g))) := by
  have hd : 0 < (relation Q g).natDegree := by rwa [relation_degree]
  exact (AdjoinRoot.of.injective_of_degree_ne_zero
    (natDegree_pos_iff_degree_pos.mp hd).ne').comp C_injective

include hQ hu in
theorem scalar_prime [UniqueFactorizationMonoid (AdjoinRoot (relation Q g))]
    (hg : 0 < g.natDegree) (hc : Nat.Coprime g.natDegree Q.natDegree)
    {f : T} (hf : Prime f) : Prime (algebraMap T (AdjoinRoot (relation Q g)) f) := by
  let ρ := algebraMap T (AdjoinRoot (relation Q g))
  have hi : Function.Injective ρ := coefficient_injective _ hQ
  have hn := (map_ne_zero_iff _ hi).mpr hf.ne_zero
  have h1 : (1 : AdjoinRoot (relation Q g)) ≠ 0 :=
    fun h ↦ one_ne_zero (hi ((map_one ρ).trans (h.trans (map_zero ρ).symm)))
  apply Irreducible.prime
  refine ⟨?_, ?_⟩
  · intro hu'
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu'
    obtain ⟨b, hb⟩ := (scalar_factors hQ hu hg hc (hy ▸ h1 : ρ f * y ≠ 0)
      ⟨1, hy.trans (map_one ρ).symm⟩).2
    exact hf.not_isUnit (IsUnit.of_mul_eq_one b
      (hi (by rw [_root_.map_mul, ← hb, hy, map_one])))
  · intro x y he
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := scalar_factors hQ hu hg hc
      (he ▸ hn : x * y ≠ 0) ⟨f, he.symm⟩
    exact (hf.irreducible.isUnit_or_isUnit (show f = a * b from
      hi (he.trans (_root_.map_mul ρ _ _).symm))).imp (IsUnit.map ρ) (IsUnit.map ρ)

end KorasRussell.PolynomialCover.Splitting
