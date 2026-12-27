module

public import KorasRussell.CyclicCovers.Splitting.UnitDefinitions
public import KorasRussell.CyclicCovers.Splitting.Product
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # The factors of the leading binomial -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {L : Type*} [Field L] {r : ℕ}

/-- Factor off a monomial so that every remaining exponent is
a multiple of the modulus. -/
theorem compressed (hr : 0 < r) {F : L[X]} (hn : F ≠ 0)
    (h : ∀ i ∈ F.support, ∀ j ∈ F.support, Nat.ModEq r i j) :
    ∃ (a : ℕ) (H : L[X]), F = X ^ a * expand L r H := by
  let a := F.support.min' (support_nonempty.mpr hn)
  have ha : a ∈ F.support := Finset.min'_mem _ _
  have hx : X ^ a ∣ F := by
    rw [X_pow_dvd_iff]
    intro i hi
    by_contra hn'
    exact hi.not_ge (Finset.min'_le _ _ (mem_support_iff.mpr hn'))
  obtain ⟨G, hG⟩ := hx
  have he : G = expand L r (contract r G) := by
    ext j
    rw [coeff_expand hr, coeff_contract hr.ne']
    split
    · rename_i hdiv
      rw [Nat.div_mul_cancel hdiv]
    · rename_i hdiv
      by_contra hn'
      have hmem : j + a ∈ F.support := by
        rw [mem_support_iff, hG, mul_comm, coeff_mul_X_pow]
        exact hn'
      apply hdiv
      apply Nat.modEq_zero_iff_dvd.mp
      exact Nat.ModEq.add_right_cancel' a (by rw [zero_add]; exact h _ hmem _ ha)
  exact ⟨a, _, hG.trans (congrArg (X ^ a * ·) he)⟩

/-- An irreducible factor remains coprime to a leading form unless its
whole expansion divides that form. -/
theorem branch_coprime (hr : 0 < r) {F h : L[X]} (hn : F ≠ 0)
    (hs : ∀ i ∈ F.support, ∀ j ∈ F.support, Nat.ModEq r i j)
    (hi : Irreducible h) (hx : ¬ X ∣ expand L r h)
    (hd : ¬ expand L r h ∣ F) : IsCoprime (expand L r h) F := by
  obtain ⟨a, G, hG⟩ := compressed hr hn hs
  rw [hG] at hd ⊢
  have hnot : ¬ h ∣ G := fun h' ↦ hd (dvd_mul_of_dvd_right
    (_root_.map_dvd (expand L r) h') _)
  have hcop := (irreducible_X.coprime_iff_not_dvd.mpr hx).symm
  exact hcop.pow_right.mul_right ((hi.coprime_iff_not_dvd.mpr hnot).map _)

/-- Test divisibility by a squarefree polynomial one monic irreducible
factor at a time, after applying the expansion homomorphism. -/
theorem expand_dvd_of_all (r : ℕ) (B H : L[X]) (hs : Squarefree B)
    (ht : ∀ h : L[X], h.Monic → Irreducible h → h ∣ B → expand L r h ∣ H) :
    expand L r B ∣ H := by
  classical
  induction B using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hs.ne_zero rfl).elim
  | unit u hu => exact (hu.map (expand L r)).dvd
  | mul a p _ hp ih =>
    obtain ⟨hcop, _, ha⟩ := squarefree_mul_iff.mp hs
    have hn := normalize_associated p
    have hdiv := ht _ (monic_normalize hp.ne_zero) (hn.symm.irreducible hp)
      (hn.dvd.trans (dvd_mul_right _ _))
    rw [_root_.map_mul]
    exact (hcop.isCoprime.map (expand L r).toRingHom).mul_dvd
      ((hn.symm.map (expand L r)).dvd.trans hdiv)
      (ih ha (fun h hm hi hd ↦ ht h hm hi (hd.trans (dvd_mul_left _ _))))

variable {Q g : L[X]}

theorem finite_branches (hQ : 0 < Q.natDegree) (g : L[X]) : Finite (branches Q g) := by
  let B := X ^ Nat.gcd Q.natDegree g.natDegree - C (g.leadingCoeff / Q.leadingCoeff)
  let := fintypeSubtypeMonicDvd B (X_pow_sub_C_ne_zero (Nat.gcd_pos_of_pos_left _ hQ) _)
  exact Finite.of_injective
    (fun h : branches Q g ↦ (⟨h.val, h.property.1, h.property.2.2⟩ : {h : L[X] // h.Monic ∧ h ∣ B}))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun z : {h : L[X] // h.Monic ∧ h ∣ B} ↦ z.val) h))

theorem expand_binomial (Q g : L[X]) (hr : r * Nat.gcd Q.natDegree g.natDegree = Q.natDegree) :
    expand L r (X ^ Nat.gcd Q.natDegree g.natDegree - C (g.leadingCoeff / Q.leadingCoeff)) =
      X ^ Q.natDegree - C (g.leadingCoeff / Q.leadingCoeff) := by
  rw [_root_.map_sub, _root_.map_pow, expand_X, ← pow_mul, hr, expand_C]

theorem branch_dvd_initial (hQ : 0 < Q.natDegree)
    (hr : r * Nat.gcd Q.natDegree g.natDegree = Q.natDegree) (h : branches Q g) :
    expand L r h.val ∣ C Q.leadingCoeff * X ^ Q.natDegree - C g.leadingCoeff := by
  have hd := _root_.map_dvd (expand L r) h.property.2.2
  rw [expand_binomial Q g hr] at hd
  have hb := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ)
  have he : C Q.leadingCoeff * (X ^ Q.natDegree - C (g.leadingCoeff / Q.leadingCoeff)) =
      C Q.leadingCoeff * X ^ Q.natDegree - C g.leadingCoeff := by
    rw [mul_sub, ← _root_.map_mul, mul_div_cancel₀ _ hb]
  rw [← he]
  exact dvd_mul_of_dvd_right hd _

theorem branch_avoid_X (hQ : 0 < Q.natDegree) (hg : 0 < g.natDegree)
    (hr : r * Nat.gcd Q.natDegree g.natDegree = Q.natDegree) (h : branches Q g) :
    ¬ X ∣ expand L r h.val := by
  intro hd
  have hdiv := hd.trans (branch_dvd_initial hQ hr h)
  have ha := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg)
  have := _root_.map_dvd (evalRingHom 0) hdiv
  simp [zero_pow hQ.ne', ha] at this

theorem branch_cover [CharZero L] (hQ : 0 < Q.natDegree) (hg : 0 < g.natDegree)
    (hr : r * Nat.gcd Q.natDegree g.natDegree = Q.natDegree)
    (F : L[X]) (hF : F ≠ 0) (hdeg : F.natDegree < Q.natDegree) :
    ∃ h : branches Q g, ¬ expand L r h.val ∣ F := by
  by_contra! h
  have hn := Nat.gcd_pos_of_pos_left g.natDegree hQ
  have ha := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg)
  have hb := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ)
  have hsep := separable_X_pow_sub_C _ (Nat.cast_ne_zero.mpr hn.ne') (div_ne_zero ha hb)
  have hd := expand_dvd_of_all r _ F hsep.squarefree
    (fun p hm hi hdiv ↦ h ⟨p,hm,hi,hdiv⟩)
  rw [expand_binomial Q g hr] at hd
  have hle := natDegree_le_of_dvd hd hF
  rw [natDegree_X_pow_sub_C] at hle
  exact hdeg.not_ge hle

end KorasRussell.PolynomialCover.Splitting
