module

public import KorasRussell.CyclicCovers.Splitting.Curve
public import KorasRussell.CyclicCovers.Splitting.Reduced
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Smoothness by lifting through arbitrary square-zero ideals -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting.Curve

variable {L : Type*} [Field L] (Q g : L[X])

/-- The two partial derivatives have no common zero when all constant
translates of the marked polynomial are separable. -/
theorem gradient_coprime {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (κ : K →+* L) (P : K[X]) (hP : 0 < P.natDegree)
    (hQ : Q = P.map κ) (hg : ∀ c : K, (g - C (κ c)).Separable) :
    IsCoprime (aeval (u Q g) (derivative Q)) (aeval (w Q g) (derivative g)) := by
  let U := u Q g
  let W := w Q g
  have hlin (c : K) :
      IsCoprime (aeval U (X - C (κ c))) (aeval W (derivative g)) := by
    have hc : IsCoprime (g - C (κ (eval c P))) (derivative g) := by
      have hh := hg (eval c P)
      unfold Polynomial.Separable at hh
      rwa [map_sub, derivative_C, sub_zero] at hh
    apply IsCoprime.of_isCoprime_of_dvd_left (hc.map (aeval W).toRingHom)
    have hd := _root_.map_dvd (aeval U) (X_sub_C_dvd_sub_C_eval (p := Q) (a := κ c))
    rw [_root_.map_sub (aeval U) Q, aeval_C, eq, show eval (κ c) Q = κ (eval c P) by
      rw [hQ, eval_map, eval₂_at_apply]] at hd
    change aeval U (X - C (κ c)) ∣ aeval W (g - C (κ (eval c P)))
    conv_rhs => rw [aeval_sub, aeval_C]
    exact hd
  have hall (p : K[X]) (hn : p ≠ 0) :
      IsCoprime (aeval U (p.map κ)) (aeval W (derivative g)) := by
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => exact (hn rfl).elim
    | unit a ha =>
      exact IsCoprime.of_isCoprime_of_dvd_left isCoprime_one_left
        (((ha.map (mapRingHom κ)).map (aeval U)).dvd)
    | mul a p ha hp ih =>
      rw [Polynomial.map_mul, _root_.map_mul]
      apply IsCoprime.mul_left _ (ih ha)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p (degree_pos_of_irreducible hp).ne'
      have hd := Polynomial.map_dvd κ ((irreducible_X_sub_C c).dvd_symm hp (dvd_iff_isRoot.mpr hc))
      rw [Polynomial.map_sub, map_X, map_C] at hd
      exact IsCoprime.of_isCoprime_of_dvd_left (hlin c) (_root_.map_dvd _ hd)
  have he : derivative Q = (derivative P).map κ := by rw [hQ, derivative_map]
  rw [he]
  exact hall _ (derivative_ne_zero.mpr hP.ne')

theorem smooth (h : IsCoprime (aeval (u Q g) (derivative Q)) (aeval (w Q g) (derivative g))) :
    Algebra.Smooth L (Curve Q g) := by
  refine ⟨Algebra.FormallySmooth.iff_comp_surjective.mpr ?_, inferInstance⟩
  intro B _ _ I hI f
  let π := Ideal.Quotient.mkₐ L I
  obtain ⟨x, hx⟩ := Ideal.Quotient.mkₐ_surjective L I (f (w Q g))
  obtain ⟨y, hy⟩ := Ideal.Quotient.mkₐ_surjective L I (f (u Q g))
  obtain ⟨a', b', hh⟩ := h.map f.toRingHom
  obtain ⟨a, ha⟩ := Ideal.Quotient.mkₐ_surjective L I a'
  obtain ⟨b, hb⟩ := Ideal.Quotient.mkₐ_surjective L I b'
  let d := aeval y Q - aeval x g
  have hd : d ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (aeval y Q - aeval x g) = 0
    rw [_root_.map_sub, ← aeval_algHom_apply, ← aeval_algHom_apply, hy, hx,
      aeval_algHom_apply, aeval_algHom_apply, eq, sub_self]
  have hδ : a * aeval y (derivative Q) + b * aeval x (derivative g) - 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (_ - 1) = 0
    rw [_root_.map_sub, _root_.map_add, _root_.map_mul, _root_.map_mul, ha, hb,
      ← aeval_algHom_apply, ← aeval_algHom_apply, hy, hx,
      aeval_algHom_apply, aeval_algHom_apply, map_one, sub_eq_zero]
    exact hh
  have hmul {r s : B} (hr : r ∈ I) (hs : s ∈ I) : r * s = 0 := by
    have hmem := Ideal.mul_mem_mul hr hs
    rwa [← pow_two, hI, Ideal.mem_bot] at hmem
  have h₁ := I.mul_mem_left b hd
  have h₂ := I.mul_mem_left (-a) hd
  have he : aeval (y + -a * d) Q = aeval (x + b * d) g := by
    rw [aeval_add_of_sq_eq_zero _ _ _ (by rw [pow_two]; exact hmul h₂ h₂),
      aeval_add_of_sq_eq_zero _ _ _ (by rw [pow_two]; exact hmul h₁ h₁)]
    have he := hmul hδ hd
    unfold d at he ⊢
    linear_combination -he
  refine ⟨lift Q g (x + b * d) (y + -a * d) he, ?_⟩
  have hz : π d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hd
  apply hom_ext
  · rw [AlgHom.comp_apply, lift_w, _root_.map_add, _root_.map_mul, hz, mul_zero, add_zero, hx]
  · rw [AlgHom.comp_apply, lift_u, _root_.map_add, _root_.map_mul, hz, mul_zero, add_zero, hy]

end KorasRussell.PolynomialCover.Splitting.Curve
