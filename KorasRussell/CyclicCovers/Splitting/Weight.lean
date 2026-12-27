module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Weighted leading forms in two variables

For coprime weights `r,s`, substitute `w = W^r`, `u = V W^s`.
The highest coefficient in `W` is a polynomial in `V` with all powers
congruent modulo `r`. Its degree is bounded by the original degree in `u`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {T : Type*} [CommRing T] (r s : ℕ)

/-- Record both weight and the original exponent of `u`. -/
def scale : T[X][X] →+* T[X][X] :=
  eval₂RingHom ((mapRingHom C).comp (expand T r).toRingHom) (C X * X ^ s)

theorem scale_C (a : T[X]) : scale r s (C a) = (expand T r a).map C := by
  rw [scale, coe_eval₂RingHom, eval₂_C]
  rfl

theorem scale_X : scale (T := T) r s X = C X * X ^ s := by
  rw [scale, coe_eval₂RingHom, eval₂_X]

theorem scale_monomial (a : T[X]) (n : ℕ) :
    scale r s (monomial n a) = C (X ^ n) * ((expand T r a) * X ^ (s * n)).map C := by
  rw [← C_mul_X_pow_eq_monomial, _root_.map_mul, _root_.map_pow, scale_C, scale_X,
    mul_pow, ← _root_.map_pow, ← pow_mul, Polynomial.map_mul, Polynomial.map_pow, map_X]
  ac_rfl

theorem scale_coeff (F : T[X][X]) (k j : ℕ) :
    ((scale r s F).coeff k).coeff j =
      (expand T r (F.coeff j) * X ^ (s * j)).coeff k := by
  induction F using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [_root_.map_add, coeff_add, coeff_add, ha, hb, coeff_add, _root_.map_add, add_mul, coeff_add]
  | monomial n a =>
    rw [scale_monomial, coeff_C_mul, coeff_map, mul_comm, coeff_C_mul_X_pow, coeff_monomial_apply]
    by_cases h : j = n
    · rw [h, ite_eq_left rfl, ite_eq_left rfl]
    · simp [h]

variable {r s}

theorem scale_coeff_exact (hr : 0 < r) (s : ℕ) (F : T[X][X]) (i j : ℕ) :
    ((scale r s F).coeff (r * i + s * j)).coeff j = (F.coeff j).coeff i := by
  rw [scale_coeff, coeff_mul_X_pow, coeff_expand_mul' hr]

theorem scale_injective (hr : 0 < r) (s : ℕ) : Function.Injective (scale (T := T) r s) := by
  intro F G he
  ext j i
  rw [← scale_coeff_exact hr s, ← scale_coeff_exact hr s G, he]

theorem scale_coeff_support (hr : 0 < r) {F : T[X][X]} {k j : ℕ}
    (h : ((scale r s F).coeff k).coeff j ≠ 0) :
    ∃ i, r * i + s * j = k ∧ (F.coeff j).coeff i ≠ 0 := by
  rw [scale_coeff, coeff_mul_X_pow'] at h
  split at h
  · rename_i hle
    rw [coeff_expand hr] at h
    split at h
    · rename_i hd
      exact ⟨_, by rw [Nat.mul_div_cancel' hd, Nat.sub_add_cancel hle], h⟩
    · exact (h rfl).elim
  · exact (h rfl).elim

theorem scale_constant_iff (hr : 0 < r) (hs : 0 < s) {F : T[X][X]} :
    (scale r s F).natDegree = 0 ↔ ∃ c : T, F = C (C c) := by
  constructor
  · intro hn
    have hz : ∀ i j, 0 < r * i + s * j → (F.coeff j).coeff i = 0 := by
      intro i j h
      rw [← scale_coeff_exact hr s, coeff_eq_zero_of_natDegree_lt (hn.trans_lt h), coeff_zero]
    have hF : F.natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      ext i
      rw [coeff_zero]
      exact hz i j (Nat.add_pos_right _ (Nat.mul_pos hs hj))
    have hC : (F.coeff 0).natDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      exact hz i 0 (Nat.add_pos_left (Nat.mul_pos hr hi) _)
    exact ⟨_, (eq_C_of_natDegree_eq_zero hF).trans (congrArg C (eq_C_of_natDegree_eq_zero hC))⟩
  · rintro ⟨c, rfl⟩
    rw [scale_C, expand_C, map_C, natDegree_C]

theorem top_degree_le (r s : ℕ) (F : T[X][X]) :
    (scale r s F).leadingCoeff.natDegree ≤ F.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [leadingCoeff, scale_coeff, coeff_eq_zero_of_natDegree_lt hj,
    map_zero, zero_mul, coeff_zero]

theorem congruent_support (hr : 0 < r) (hc : Nat.Coprime r s)
    {F : T[X][X]} {i j : ℕ} (hi : i ∈ (scale r s F).leadingCoeff.support)
    (hj : j ∈ (scale r s F).leadingCoeff.support) :
    Nat.ModEq r i j := by
  obtain ⟨a, ha, _⟩ := scale_coeff_support hr (mem_support_iff.mp hi)
  obtain ⟨b, hb, _⟩ := scale_coeff_support hr (mem_support_iff.mp hj)
  apply Nat.ModEq.cancel_right_of_coprime hc
  change i * s % r = j * s % r
  have he := congrArg (· % r) (ha.trans hb.symm)
  simp only [Nat.mul_add_mod] at he
  rwa [Nat.mul_comm i, Nat.mul_comm j]

end KorasRussell.PolynomialCover.Splitting
