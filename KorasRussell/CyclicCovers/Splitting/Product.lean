module

public import KorasRussell.CyclicCovers.Splitting.Representative

/-! # Multiplication of weighted leading forms modulo the initial relation -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

section Congruence

variable {R : Type*} [CommRing R] [IsDomain R]

theorem leading_congruence {E A B : R[X]} (hd : E ∣ A - B)
    (ha : ¬ E.leadingCoeff ∣ A.leadingCoeff) (hb : ¬ E.leadingCoeff ∣ B.leadingCoeff) :
    A.natDegree = B.natDegree ∧ E.leadingCoeff ∣ A.leadingCoeff - B.leadingCoeff := by
  have hh := leadingCoeff_dvd_leadingCoeff hd
  have he : A.natDegree = B.natDegree := by
    rcases lt_trichotomy A.natDegree B.natDegree with h | h | h
    · rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree h), dvd_neg] at hh
      exact (hb hh).elim
    · exact h
    · rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree h)] at hh
      exact (ha hh).elim
  refine ⟨he, ?_⟩
  have hle := natDegree_sub_le A B
  rw [he, max_self] at hle
  rcases hle.eq_or_lt with h | h
  · rw [← coeff_natDegree (p := A - B), h, coeff_sub, ← he, coeff_natDegree, he, coeff_natDegree] at hh
    exact hh
  · have hz := coeff_eq_zero_of_natDegree_lt h
    rw [coeff_sub, ← he, coeff_natDegree, he, coeff_natDegree] at hz
    rw [hz]
    exact dvd_zero _

end Congruence

variable {T : Type*} [CommRing T] {Q g : T[X]} (hQ : 0 < Q.natDegree) (hu : IsUnit Q.leadingCoeff)

/-- Weighted degree of the reduced representative. -/
def weight (r s : ℕ) (x : AdjoinRoot (relation Q g)) :=
  (scale r s (representative hQ hu x)).natDegree

/-- Weighted leading coefficient, in the auxiliary variable `V`. -/
def top (r s : ℕ) (x : AdjoinRoot (relation Q g)) :=
  (scale r s (representative hQ hu x)).leadingCoeff

theorem top_degree (r s : ℕ) (x : AdjoinRoot (relation Q g)) :
    (top hQ hu r s x).natDegree < Q.natDegree :=
  (top_degree_le r s _).trans_lt (representative_spec hQ hu x).1

theorem top_ne_zero {r : ℕ} (hr : 0 < r) (s : ℕ) {x : AdjoinRoot (relation Q g)} (hx : x ≠ 0) :
    top hQ hu r s x ≠ 0 :=
  leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (scale_injective hr s)).mpr
    (representative_ne_zero hQ hu hx))

variable [IsDomain T] {r s : ℕ}

theorem weight_zero_iff (hr : 0 < r) (hs : 0 < s) {x : AdjoinRoot (relation Q g)} :
    weight hQ hu r s x = 0 ↔ ∃ c : T, x = algebraMap T (AdjoinRoot (relation Q g)) c := by
  rw [weight, scale_constant_iff hr hs]
  constructor
  · rintro ⟨c, he⟩
    exact ⟨c, (mk_representative hQ hu x).symm.trans (by rw [he]; rfl)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, representative_scalar hQ hu c⟩

/-- The weighted degree adds and the leading forms multiply modulo the
initial binomial as soon as the product of the leading forms survives. -/
theorem weight_product (hr : 0 < r) (hs : 0 < s) (hdeg : r * g.natDegree = s * Q.natDegree)
    {x y : AdjoinRoot (relation Q g)} (hxy : x * y ≠ 0)
    (ht : ¬ (C Q.leadingCoeff * X ^ Q.natDegree - C g.leadingCoeff) ∣
      top hQ hu r s x * top hQ hu r s y) :
    weight hQ hu r s (x * y) = weight hQ hu r s x + weight hQ hu r s y ∧
    (C Q.leadingCoeff * X ^ Q.natDegree - C g.leadingCoeff) ∣
      top hQ hu r s x * top hQ hu r s y - top hQ hu r s (x * y) := by
  have hh := _root_.map_dvd (scale r s) (representative_product hQ hu x y)
  rw [_root_.map_sub, _root_.map_mul] at hh
  have ha := scale_relation_leading Q g hQ hr hs hdeg
  have hb : ¬ (scale r s (relation Q g)).leadingCoeff ∣ top hQ hu r s (x * y) :=
    not_dvd_of_natDegree_lt (top_ne_zero hQ hu hr s hxy)
      ((top_degree hQ hu r s _).trans_eq (scale_relation_degree Q g hQ hr hs hdeg).symm)
  obtain ⟨he, h⟩ := leading_congruence hh (by rw [ha, leadingCoeff_mul]; exact ht) hb
  have hne (a : AdjoinRoot (relation Q g)) (hn : a ≠ 0) :
      scale r s (representative hQ hu a) ≠ 0 :=
    (map_ne_zero_iff _ (scale_injective hr s)).mpr (representative_ne_zero hQ hu hn)
  rw [natDegree_mul (hne _ (left_ne_zero_of_mul hxy)) (hne _ (right_ne_zero_of_mul hxy))] at he
  rw [ha, leadingCoeff_mul] at h
  exact ⟨he.symm, h⟩

end KorasRussell.PolynomialCover.Splitting
