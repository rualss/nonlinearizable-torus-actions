module

public import KorasRussell.CyclicCovers.Splitting.Curve
public import KorasRussell.CyclicCovers.Splitting.UnitRank
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.Tactic.LinearCombination

/-!
# Connectedness and irreducibility of separated polynomial curves

A nonzero idempotent has additive weighted degree on at least one branch.
Its degree must therefore be zero, hence it is scalar. For a curve satisfying
the Jacobian condition, two factors would be comaximal and would supply a
nontrivial idempotent.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting.Curve

variable {L : Type*} [Field L] (Q g : L[X])

theorem connected [CharZero L] (hQ : 0 < Q.natDegree) (hg : 0 < g.natDegree)
    (x : Curve Q g) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  by_cases hn : x = 0
  · exact Or.inl hn
  let d := Nat.gcd Q.natDegree g.natDegree
  let r := Q.natDegree / d
  let s := g.natDegree / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ hQ
  have hr : 0 < r := Nat.div_gcd_pos_of_pos_left _ hQ
  have hs : 0 < s := Nat.div_gcd_pos_of_pos_right _ hg
  have hc : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hd
  have hrd : r * d = Q.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hsd : s * d = g.natDegree := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have he : r * g.natDegree = s * Q.natDegree := by rw [← hsd, ← hrd, mul_left_comm]
  have hu : IsUnit Q.leadingCoeff := isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ))
  obtain ⟨j,hj⟩ := branch_cover hQ hg hrd _ (top_ne_zero hQ hu hr s hn) (top_degree hQ hu _ _ _)
  have hw := (branch_product hQ hg hu hr hs hc hrd he j (show x * x ≠ 0 by rw [hx]; exact hn) hj hj).2
  rw [hx] at hw
  obtain ⟨c, rfl⟩ := (weight_zero_iff hQ hu hr hs (x := x)).mp (by omega)
  have := nontrivial_of_ne _ _ hn
  have hc' : c * c = c := (algebraMap L (Curve Q g)).injective
    (by rw [_root_.map_mul]; exact hx)
  rcases IsIdempotentElem.eq_zero_or_one hc' with rfl | rfl
  · exact Or.inl (map_zero _)
  · exact Or.inr (map_one _)

def dW : Derivation L L[X][X] L[X][X] :=
  PolynomialModule.equivPolynomialSelf.toLinearMap.compDer
    (derivative' (R := L)).mapCoeffs

theorem dW_C (p : L[X]) : dW (C p) = C (derivative p) := by
  ext i : 2
  change derivative ((C p).coeff i) = _
  rw [coeff_C, coeff_C]
  split <;> simp

theorem dW_map (p : L[X]) : dW (p.map C) = 0 := by
  ext i : 2
  change derivative ((p.map C).coeff i) = _
  rw [coeff_map, derivative_C, coeff_zero]

theorem factors_coprime
    (h : IsCoprime (aeval (u Q g) (derivative Q)) (aeval (w Q g) (derivative g)))
    {F G : L[X][X]} (he : relation Q g = F * G) :
    IsCoprime (AdjoinRoot.mk (relation Q g) F) (AdjoinRoot.mk (relation Q g) G) := by
  let π := AdjoinRoot.mk (relation Q g)
  have h₁ := congrArg derivative he
  rw [relation, map_sub, derivative_C, sub_zero, derivative_map, derivative_mul] at h₁
  have h₂ := congrArg dW he
  rw [relation, map_sub, dW_C, dW_map, zero_sub, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul] at h₂
  rw [aeval_u, aeval_w] at h
  obtain ⟨a,b,hab⟩ := h
  change a * π _ + b * π (C (derivative g)) = 1 at hab
  rw [h₁, neg_eq_iff_eq_neg.mp h₂,
    _root_.map_add, _root_.map_mul, _root_.map_mul, _root_.map_neg, _root_.map_add,
    _root_.map_mul, _root_.map_mul] at hab
  refine ⟨a * π (derivative G) - b * π (dW G), a * π (derivative F) - b * π (dW F), ?_⟩
  change _ * π F + _ * π G = 1
  linear_combination hab

theorem domain [CharZero L] (hQ : 0 < Q.natDegree) (hg : 0 < g.natDegree)
    (h : IsCoprime (aeval (u Q g) (derivative Q)) (aeval (w Q g) (derivative g))) :
    IsDomain (Curve Q g) := by
  let π := AdjoinRoot.mk (relation Q g)
  have hd : 0 < (relation Q g).natDegree := by rwa [relation_degree]
  apply AdjoinRoot.isDomain_of_prime
  apply Irreducible.prime
  refine ⟨fun hu ↦ hd.ne' (natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro F G he
  have hn : F * G ≠ 0 := he ▸ ne_zero_of_natDegree_gt hd
  have hz : π F * π G = 0 := by
    rw [← _root_.map_mul, ← he]
    exact AdjoinRoot.mk_self
  obtain ⟨a,b,hab⟩ := factors_coprime Q g h he
  change a * π F + b * π G = 1 at hab
  have hid : (a * π F) * (a * π F) = a * π F := by
    linear_combination a * π F * hab - a * b * hz
  rcases connected Q g hQ hg _ hid with h0 | h1
  · have hF : π F = 0 := by linear_combination π F * h0 + b * hz - π F * hab
    have hdiv := AdjoinRoot.mk_eq_zero.mp hF
    rw [he] at hdiv
    exact Or.inr ((mul_dvd_left_iff_isUnit (left_ne_zero_of_mul hn)).mp hdiv)
  · have hG : π G = 0 := by linear_combination a * hz - π G * h1
    have hdiv := AdjoinRoot.mk_eq_zero.mp hG
    rw [he] at hdiv
    exact Or.inl ((mul_dvd_right_iff_isUnit (right_ne_zero_of_mul hn)).mp hdiv)

end KorasRussell.PolynomialCover.Splitting.Curve
