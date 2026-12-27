module

public import KorasRussell.CyclicCovers.Splitting.Initial

/-! # Reduced representatives of elements in a monogenic extension -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {R : Type*} [CommRing R] {p : R[X]}

/-- Division by a unit-leading polynomial gives a reduced representative. -/
theorem exists_representative (hp : 0 < p.natDegree) (hu : IsUnit p.leadingCoeff)
    (x : AdjoinRoot p) :
    ∃ a : R[X], a.natDegree < p.natDegree ∧ AdjoinRoot.mk p a = x := by
  let q := C (↑hu.unit⁻¹ : R) * p
  have hm : q.Monic := by
    unfold q Monic
    rw [leadingCoeff_C_mul_of_isUnit (hu.unit⁻¹).isUnit, hu.val_inv_mul]
  have hn : q.natDegree = p.natDegree := natDegree_C_mul_of_isUnit (hu.unit⁻¹).isUnit p
  have hq : q ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hn
    omega
  obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨b %ₘ q, (natDegree_modByMonic_lt b hm hq).trans_eq hn, ?_⟩
  have hz : AdjoinRoot.mk p q = 0 := by
    unfold q
    rw [_root_.map_mul, AdjoinRoot.mk_self, mul_zero]
  rw [modByMonic_eq_sub_mul_div, _root_.map_sub, _root_.map_mul, hz, zero_mul, sub_zero]

/-- Every reduced polynomial is determined by its class. -/
theorem reduced_unique [IsDomain R] {a b : R[X]}
    (ha : a.natDegree < p.natDegree) (hb : b.natDegree < p.natDegree)
    (he : AdjoinRoot.mk p a = AdjoinRoot.mk p b) : a = b := by
  apply sub_eq_zero.mp
  by_contra hn
  exact not_dvd_of_natDegree_lt hn ((natDegree_sub_le a b).trans_lt (max_lt ha hb))
    (AdjoinRoot.mk_eq_mk.mp he)

variable {T : Type*} [CommRing T] {Q g : T[X]} (hQ : 0 < Q.natDegree)
    (hu : IsUnit Q.leadingCoeff)

/-- Write `x` uniquely as a polynomial of degree less than `deg Q` in `u`. -/
def representative (x : AdjoinRoot (relation Q g)) : T[X][X] :=
  (exists_representative (p := relation Q g)
    (by rwa [relation_degree]) (by rw [relation_leading Q g hQ]; exact hu.map C) x).choose

theorem representative_spec (x : AdjoinRoot (relation Q g)) :
    (representative hQ hu x).natDegree < Q.natDegree ∧
    AdjoinRoot.mk _ (representative hQ hu x) = x := by
  have h := (exists_representative (p := relation Q g)
    (by rwa [relation_degree]) (by rw [relation_leading Q g hQ]; exact hu.map C) x).choose_spec
  exact ⟨h.1.trans_eq (relation_degree Q g), h.2⟩

@[simp] theorem mk_representative (x : AdjoinRoot (relation Q g)) :
    AdjoinRoot.mk _ (representative hQ hu x) = x :=
  (representative_spec hQ hu x).2

theorem representative_ne_zero {x : AdjoinRoot (relation Q g)} (hx : x ≠ 0) :
    representative hQ hu x ≠ 0 := by
  intro he
  exact hx ((mk_representative hQ hu x).symm.trans (by rw [he, map_zero]))

theorem representative_scalar [IsDomain T] (c : T) :
    representative hQ hu (algebraMap T (AdjoinRoot (relation Q g)) c) = C (C c) := by
  apply reduced_unique (p := relation Q g)
  · rw [relation_degree]
    exact (representative_spec hQ hu _).1
  · rw [relation_degree, natDegree_C]
    exact hQ
  · rw [mk_representative]
    rfl

theorem representative_product (x y : AdjoinRoot (relation Q g)) :
    relation Q g ∣ representative hQ hu x * representative hQ hu y - representative hQ hu (x * y) :=
  AdjoinRoot.mk_eq_mk.mp (by rw [_root_.map_mul, mk_representative, mk_representative,
    mk_representative])

end KorasRussell.PolynomialCover.Splitting
