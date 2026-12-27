module

public import KorasRussell.CyclicCovers.Splitting.FactorDegree
public import KorasRussell.CyclicCovers.Splitting.Reduced

/-! # The degrees and number of factors of a cyclic equation -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {K L E : Type*} [Field K] [IsAlgClosed K] [Field L] [Field E]

/-- In a field containing algebraically closed constants, equal positive
powers differ by a scalar root of unity. -/
theorem equal_powers_descend (κ : K →+* L) (ρ : L →+* E)
    {m : ℕ} (hm : 0 < m) {a : E} {b : L} (he : a ^ m = ρ b ^ m) :
    ∃ c : L, a = ρ c := by
  by_cases hb : ρ b = 0
  · rw [hb, zero_pow hm.ne'] at he
    exact ⟨0, (eq_zero_of_pow_eq_zero he).trans (map_zero ρ).symm⟩
  let z := a / ρ b
  have hz : z ^ m = 1 := by rw [show z = _ from rfl, div_pow, he, div_self (pow_ne_zero _ hb)]
  have hex : ∃ c : K, z = (ρ.comp κ) c := by
    by_contra! h
    have hc := coprime_shift (ρ.comp κ) X z h (X ^ m - C 1) (X_pow_sub_C_ne_zero hm 1)
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_one] at hc
    exact (irreducible_X_sub_C z).not_isUnit
      (hc.symm.isUnit_of_dvd (dvd_iff_isRoot.mpr (by simp [IsRoot.def, hz])))
  obtain ⟨c, hc⟩ := hex
  exact ⟨κ c * b, by rw [_root_.map_mul]; exact (div_eq_iff hb).mp hc⟩

omit [IsAlgClosed K] in
theorem minimal_exponent_dvd (ρ : L →+* E) {ξ : E} (hξ : ξ ≠ 0) {t : ℕ} (ht : 0 < t)
    (hmin : ∀ (n : ℕ) (b : L), 0 < n → ξ ^ n = ρ b → t ≤ n)
    (hb : ∃ b : L, ξ ^ t = ρ b) {m : ℕ} {a : L} (ha : ξ ^ m = ρ a) : t ∣ m := by
  obtain ⟨b, hb⟩ := hb
  have hbn : ρ b ≠ 0 := hb ▸ pow_ne_zero t hξ
  apply Nat.dvd_of_mod_eq_zero
  by_contra h
  have hr : ξ ^ (m % t) = ρ (a / b ^ (m / t)) := by
    rw [map_div₀, _root_.map_pow, eq_div_iff (pow_ne_zero _ hbn), ← hb, ← pow_mul,
      ← pow_add, Nat.mod_add_div, ha]
  exact (Nat.mod_lt m ht).not_ge (hmin _ _ (Nat.pos_of_ne_zero h) hr)

variable {m : ℕ} {a : L}

/-- An irreducible factor of degree `t` produces an `(m/t)`-th root in
the coefficient field. Any other available exponent dividing `m` divides
this one. -/
theorem factor_exponent (κ : K →+* L) (hm : 0 < m) (ha : a ≠ 0)
    (h : factors (X ^ m - C a)) :
    h.val.natDegree ∣ m ∧ (∃ c : L, c ^ (m / h.val.natDegree) = a) ∧
      ∀ k : ℕ, k ∣ m → (∃ c : L, c ^ k = a) → k ∣ m / h.val.natDegree := by
  let p := h.val
  let t := p.natDegree
  have hp : Irreducible p := h.property.2.1
  have : Fact (Irreducible p) := ⟨hp⟩
  let ρ := algebraMap L (AdjoinRoot p)
  let ξ := AdjoinRoot.root p
  have he : ξ ^ m = ρ a := by
    have hz : AdjoinRoot.mk p (X ^ m - C a) = 0 := AdjoinRoot.mk_eq_zero.mpr h.property.2.2
    rw [_root_.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero] at hz
    exact hz
  have hξ : ξ ≠ 0 := by
    intro hz
    rw [hz, zero_pow hm.ne'] at he
    exact (map_ne_zero_iff ρ ρ.injective).mpr ha he.symm
  have ht : 0 < t := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hmin (n : ℕ) (b : L) (hn : 0 < n) (hb : ξ ^ n = ρ b) : t ≤ n := by
    have hd : p ∣ X ^ n - C b := AdjoinRoot.mk_eq_zero.mp (by
      rw [_root_.map_sub, _root_.map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero]
      exact hb)
    exact (natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero hn b)).trans_eq (natDegree_X_pow_sub_C _)
  have hnorm : (Algebra.norm L ξ) ^ m = a ^ t := by
    rw [← _root_.map_pow, he, Algebra.norm_algebraMap, (AdjoinRoot.powerBasis hp.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim hp.ne_zero]
  have hpow : ∃ c : L, ξ ^ t = ρ c := by
    apply equal_powers_descend κ ρ hm (b := Algebra.norm L ξ)
    rw [← pow_mul, Nat.mul_comm, pow_mul, he, ← _root_.map_pow, ← hnorm, _root_.map_pow]
  have hdiv := minimal_exponent_dvd ρ hξ ht hmin hpow he
  refine ⟨hdiv, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := hpow
    exact ⟨c, ρ.injective (by rw [_root_.map_pow, ← hc, ← pow_mul, Nat.mul_div_cancel' hdiv, he])⟩
  · rintro k hk ⟨c, hck⟩
    have hk' : 0 < k := Nat.pos_of_dvd_of_pos hk hm
    obtain ⟨v, hv⟩ := equal_powers_descend κ ρ hk' (a := ξ ^ (m/k)) (b := c) (by
      rw [← pow_mul, Nat.div_mul_cancel hk, he, ← _root_.map_pow, hck])
    have hd := minimal_exponent_dvd ρ hξ ht hmin hpow hv
    exact (Nat.dvd_div_iff_mul_dvd hdiv).mpr (by
      rw [Nat.mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd hk).mp hd)

/-- For a cyclic equation the number of irreducible factors is the
greatest divisor of the exponent for which the coefficient is a power. -/
theorem binomial_count [CharZero L] (κ : K →+* L) (hm : 0 < m) (ha : a ≠ 0) :
    let s := Nat.card (factors (X ^ m - C a))
    s ∣ m ∧ (∃ c : L, c ^ s = a) ∧
      ∀ k : ℕ, k ∣ m → (∃ c : L, c ^ k = a) → k ∣ s := by
  let B := X ^ m - C a
  have hd : B.natDegree = m := natDegree_X_pow_sub_C _
  have hs : Squarefree B :=
    (separable_X_pow_sub_C a (Nat.cast_ne_zero.mpr hm.ne') ha).squarefree
  obtain ⟨h⟩ := factors_nonempty (hd.symm ▸ hm : 0 < B.natDegree)
  obtain ⟨ht, ht', hmax⟩ := factor_exponent κ hm ha h
  have hmn : m / h.val.natDegree ≠ 0 := by
    intro hz
    have := Nat.div_mul_cancel ht
    rw [hz, zero_mul] at this
    exact hm.ne this
  have he (j : factors B) : j.val.natDegree = h.val.natDegree := by
    obtain ⟨hj, hj', hm'⟩ := factor_exponent κ hm ha j
    have heq : m / h.val.natDegree = m / j.val.natDegree :=
      Nat.dvd_antisymm (hm' _ (Nat.div_dvd_of_dvd ht) ht') (hmax _ (Nat.div_dvd_of_dvd hj) hj')
    apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hmn)
    rw [Nat.div_mul_cancel ht, heq, Nat.div_mul_cancel hj]
  have hc : Nat.card (factors B) = m / h.val.natDegree := by
    have htpos := Nat.pos_of_dvd_of_pos ht hm
    apply Nat.mul_right_cancel htpos
    rw [factors_card_eq_of_degree hs _ he, hd, Nat.div_mul_cancel ht]
  exact hc.symm ▸ And.intro (Nat.div_dvd_of_dvd ht) (And.intro ht' hmax)

end KorasRussell.PolynomialCover.Splitting
