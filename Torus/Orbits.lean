module

public import Torus.Nonlinear
public import Torus.Dimension
public import Torus.Binomial
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Free orbits, fixed points and separation of the actions

The maximum order of an element of a finite stabilizer is 8e + 10.
It is attained on the u-axis, with every additional coordinate equal
to one. This detects the parameter without choosing a character basis.
-/

@[expose] public section

noncomputable section
namespace Torus

variable {e d : ℕ} {R S : Type} [CommRing R] [CommRing S]

def twoUnit : ℂˣ := Units.mk0 2 two_ne_zero

theorem two_pow_ne {n : ℕ} (hn : 0 < n) : twoUnit^n ≠ 1 := by
  intro h
  have hh : ((2^n : ℕ) : ℂ) = ↑(1:ℕ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    exact (Units.val_pow_eq_pow_val twoUnit n).symm.trans (congrArg Units.val h)
  exact (Nat.one_lt_pow hn.ne' (by decide : 1 < 2)).ne' (Nat.cast_injective (R := ℂ) hh)

theorem weight_period {a : ℂˣ} {w : ℤ} {v : ℂ} (hv : v ≠ 0) (h : χ a w * v = v) :
    a ^ w.natAbs = 1 := by
  have hh : a^w = 1 := Units.ext (mul_right_cancel₀ hv (h.trans (one_mul v).symm))
  rcases w with n | n
  · exact_mod_cast hh
  · have hn : Int.negSucc n = -((n+1 : ℕ) : ℤ) := by omega
    rw [hn,zpow_neg,zpow_natCast,inv_eq_one] at hh
    exact hh

theorem fixed_zero {w : ℤ} {v : ℂ} (hw : w ≠ 0) (h : χ twoUnit w * v = v) : v = 0 := by
  by_contra hv
  exact two_pow_ne (Int.natAbs_pos.mpr hw) (weight_period hv h)

namespace Double

variable (c : Jet.Chart (e+1))

def testPoint (e d : ℕ) (R : Type) [CommRing R] : Model e d R :=
  (⟨1,1,0,0,1,by simp [branch]⟩,1)

def openFn (p : Model e d R) : R := p.1.x * p.1.t * ∏ i, p.2 i

theorem recover_unit (he : 3 ∣ e) {a b : Rˣ}
    (hx : χ a 6 = χ b 6) (ht : χ a (2*e+1) = χ b (2*e+1)) : a = b := by
  obtain ⟨k,rfl⟩ := he
  have hp : a^(6:ℤ) = b^(6:ℤ) := Units.ext hx
  have hq : a^(2*((3*k:ℕ):ℤ)+1) = b^(2*((3*k:ℕ):ℤ)+1) := Units.ext ht
  rw [show 2*((3*k:ℕ):ℤ) = 6*(k:ℤ) by omega, zpow_add, zpow_add, zpow_mul, zpow_mul,
    hp, zpow_one, zpow_one] at hq
  exact mul_left_cancel hq

theorem free (he : 3 ∣ e) (p : Model e d R) (hu : IsUnit (openFn p)) :
    Function.Injective (fun g => act g p) := by
  rw [openFn, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.prod_iff] at hu
  intro g h eq
  apply Prod.ext
  · apply recover_unit he
    · exact hu.1.1.mul_right_cancel (congrArg (fun q => q.1.x) eq)
    · exact hu.1.2.mul_right_cancel (congrArg (fun q => q.1.t) eq)
  · funext i
    exact Units.ext ((hu.2 i (Finset.mem_univ _)).mul_right_cancel
      (congrArg (fun q => q.2 i) eq))

variable [Algebra ℂ R] [Algebra ℂ S]

theorem generically_free (he : 3 ∣ e) (d : ℕ) : (action c d).GenericallyFree := by
  refine ⟨fun {_} _ _ q => openFn ((chart c).symm q), ?_, ?_, ?_⟩
  · intro R S _ _ _ _ f q
    dsimp only
    rw [← unchart_map, openFn, openFn, map_mul, map_mul, map_prod]
    rfl
  · exact ⟨chart c (testPoint e d ℂ), by simp [openFn,testPoint]⟩
  · intro R _ _ q hu g h heq
    exact free he _ hu ((chart c).injective heq)

theorem effective (he : 3 ∣ e) (d : ℕ) : (action c d).Effective := by
  intro R _ _ g h
  let p := testPoint e d R
  apply free he p (by simp [p,openFn,testPoint])
  apply (chart c).injective
  rw [← act_chart, ← act_chart, h, Action.identity]

theorem fixed (d : ℕ) : ∃! q, (action c d).Fixed q := by
  refine ⟨chart c (zeroPoint e d ℂ), ?_, ?_⟩
  · intro g
    rw [act_chart]
    apply congrArg (chart c)
    apply Prod.ext
    · apply Double.ext <;> simp [zeroPoint,origin,act,scale]
    · funext i; simp [zeroPoint,act]
  · intro q hq
    obtain ⟨p,rfl⟩ := (chart c).surjective q
    let g : GroupT d ℂ := (twoUnit, fun _ => twoUnit)
    have h := hq g
    rw [act_chart, Equiv.apply_eq_iff_eq] at h
    apply congrArg (chart c)
    apply Prod.ext
    · apply Double.ext
      · exact fixed_zero (w := 6) (by decide) (congrArg (fun q => q.1.x) h)
      · exact fixed_zero (w := 4*e+2) (by omega) (congrArg (fun q => q.1.y) h)
      · exact fixed_zero (w := -2*(e+2)) (by omega) (congrArg (fun q => q.1.z) h)
      · exact fixed_zero (w := -2*(4*e+5)) (by omega) (congrArg (fun q => q.1.u) h)
      · exact fixed_zero (w := 2*e+1) (by omega) (congrArg (fun q => q.1.t) h)
    · funext i
      exact fixed_zero (w := 1) (by decide) (by
        rw [χ,zpow_one]
        exact congrArg (fun q => q.2 i) h)
end Double

/-- A stabilizer of exponent n containing an element of that order. -/
def Action.Occurs (A : Action d) (n : ℕ) : Prop :=
  ∃ q : Aff d ℂ, (∀ g, A.act g q = q → g^n = 1) ∧
    ∃ g, A.act g q = q ∧ IsPrimitiveRoot g n

theorem Action.Conjugate.transfer {A B : Action d} (h : A.Conjugate B) {n : ℕ} :
    A.Occurs n → B.Occurs n := by
  obtain ⟨J,α,hJ⟩ := h
  rintro ⟨q,hq,g,hg,hp⟩
  refine ⟨J.app q,?_,α g, (hJ g q).symm.trans (congrArg J.app hg), ?_⟩
  · intro b hb
    obtain ⟨a,rfl⟩ := α.surjective b
    rw [← hJ, Equiv.apply_eq_iff_eq] at hb
    rw [← map_pow, hq a hb, map_one]
  · exact ⟨by rw [← map_pow,hp.pow_eq_one,map_one],
      fun k hk => hp.dvd_of_pow_eq_one k (α.injective (by rw [map_pow,hk,map_one]))⟩

theorem Action.Conjugate.symm {A B : Action d} (h : A.Conjugate B) : B.Conjugate A := by
  obtain ⟨J,α,hJ⟩ := h
  let K : Change d := {
    app := fun {_} _ _ => J.app.symm
    natural := fun f q => by
      apply J.app.injective
      rw [← J.natural,Equiv.apply_symm_apply,Equiv.apply_symm_apply] }
  refine ⟨K,α.symm,fun g q => ?_⟩
  change J.app.symm _ = A.act (α.symm g) (J.app.symm q)
  rw [Equiv.symm_apply_eq,hJ, α.apply_symm_apply,Equiv.apply_symm_apply]

namespace Double
variable (c : Jet.Chart (e+1))

theorem occurs_iff {n : ℕ} : (action c d).Occurs n ↔
    ∃ q : Model e d ℂ, (∀ g, act g q = q → g^n = 1) ∧
      ∃ g, act g q = q ∧ IsPrimitiveRoot g n := by
  unfold Action.Occurs
  rw [(chart (d := d) (R := ℂ) c).surjective.exists]
  simp only [act_chart,Equiv.apply_eq_iff_eq]

theorem occurs (d : ℕ) : (action c d).Occurs (8*e+10) := by
  let n := 8*e+10
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hw : -2*(4*(e:ℤ)+5) = -(n:ℤ) := by dsimp [n]; omega
  let q : Model e d ℂ := (⟨0,0,0,1,0,by simp [branch]⟩,1)
  apply (occurs_iff c).mpr
  refine ⟨q,?_,?_⟩
  · intro g hg
    have hu := weight_period (w := -2*(4*e+5)) (a := g.1) (v := 1) one_ne_zero
      (congrArg (fun q => q.1.u) hg)
    rw [hw, Int.natAbs_neg, Int.natAbs_natCast] at hu
    have h : g.2 = 1 := by
      funext i
      apply Units.ext
      simpa [q,act] using congrArg (fun q => q.2 i) hg
    apply Prod.ext hu
    change g.2 ^ (8*e+10) = 1
    rw [h, one_pow]
  · have hp := Complex.isPrimitiveRoot_exp n hn
    let a := Units.mk0 _ (hp.ne_zero hn)
    have ha : IsPrimitiveRoot a n := IsPrimitiveRoot.coe_units_iff.mp hp
    have he : χ a (-2*(4*e+5)) = 1 := by
      rw [χ,hw,zpow_neg,zpow_natCast,ha.pow_eq_one,inv_one,Units.val_one]
    refine ⟨(a,1),?_,?_,?_⟩
    · apply Prod.ext
      · apply Double.ext <;> simp [q,act,scale]; simpa using he
      · funext i; simp [q,act]
    · exact Prod.ext ha.pow_eq_one (one_pow n)
    · intro k hk
      exact ha.dvd_of_pow_eq_one k (congrArg Prod.fst hk)

private theorem bounded_extra {n : ℕ} (hn : 0 < n) {p : Model e d ℂ}
    (h : ∀ g, act g p = p → g^n = 1) {g : GroupT d ℂ} (hg : act g p = p) :
    g.2 = 1 := by
  funext i
  have hi : p.2 i ≠ 0 := by
    intro hi
    let b : GroupT d ℂ := (1, fun j => if j = i then twoUnit else 1)
    have hb : act b p = p := by
      apply Prod.ext (scale_one _)
      funext j
      by_cases hj : j = i <;> simp [act,b,hj,hi]
    have hn' : b.2 i ^ n = 1 := congrArg (fun a => a.2 i) (h b hb)
    exact two_pow_ne hn (by simpa [b] using hn')
  exact Units.ext (mul_right_cancel₀ hi
    ((congrArg (fun q => q.2 i) hg).trans (one_mul _).symm))

theorem occurs_bound {n : ℕ} (hn : 0 < n) (ho : (action c d).Occurs n) :
    n ≤ 8*e+10 := by
  obtain ⟨p,h,g,hg,hp⟩ := (occurs_iff c).mp ho
  have hex := bounded_extra hn h hg
  have H (w : ℤ) (v : ℂ) (hw : 0 < w.natAbs) (hb : w.natAbs ≤ 8*e+10)
      (hv : χ g.1 w * v = v) (hne : v ≠ 0) : n ≤ 8*e+10 := by
    have hk : g ^ w.natAbs = 1 := by
      apply Prod.ext (weight_period hne hv)
      change g.2 ^ w.natAbs = 1
      rw [hex,one_pow]
    exact (Nat.le_of_dvd hw (hp.dvd_of_pow_eq_one _ hk)).trans hb
  by_cases hx : p.1.x = 0
  · by_cases hy : p.1.y = 0
    · by_cases hz : p.1.z = 0
      · by_cases hu : p.1.u = 0
        · by_cases ht : p.1.t = 0
          · have hh : act (twoUnit,1) p = p := by
              apply Prod.ext
              · apply Double.ext <;> simp [act,scale,hx,hy,hz,hu,ht]
              · funext i; simp [act]
            exact (two_pow_ne hn (congrArg Prod.fst (h _ hh))).elim
          · exact H (2*e+1) _ (by omega) (by omega) (congrArg (fun q => q.1.t) hg) ht
        · exact H (-2*(4*e+5)) _ (by omega) (by omega) (congrArg (fun q => q.1.u) hg) hu
      · exact H (-2*(e+2)) _ (by omega) (by omega) (congrArg (fun q => q.1.z) hg) hz
    · exact H (4*e+2) _ (by omega) (by omega) (congrArg (fun q => q.1.y) hg) hy
  · exact H 6 _ (by omega) (by omega) (congrArg (fun q => q.1.x) hg) hx

theorem conjugate_parameter {e' : ℕ} (c' : Jet.Chart (e'+1))
    (h : (action c d).Conjugate (action c' d)) : e = e' := by
  have h₁ := occurs_bound c' (by omega) (h.transfer (occurs c d))
  have h₂ := occurs_bound c (by omega) (h.symm.transfer (occurs c' d))
  omega

end Double

def Family (d : ℕ) : Prop :=
  ∃ A : ℕ → Action d,
    (∀ i, (A i).Effective ∧ (A i).GenericallyFree ∧ (A i).ComplexityThree ∧
      (∃! q, (A i).Fixed q) ∧ ¬(A i).Linearizable) ∧
    ∀ i j, (A i).Conjugate (A j) → i = j

/-- Theorem 1. The dimensional equalities are part of the conclusion. -/
theorem main (n : ℕ) (hn : 4 ≤ n) :
    4+(n-4) = n ∧ 1+(n-4) = n-3 ∧ Family (n-4) := by
  let t (i : ℕ) := 3*(i+1)
  let c (i : ℕ) := Classical.choose (Jet.binomial_chart (k := t i+1) (by omega))
  refine ⟨by omega,by omega,fun i => Double.action (c i) (n-4),?_,?_⟩
  · intro i
    have hd : 3 ∣ t i := dvd_mul_right _ _
    exact ⟨Double.effective _ hd _, Double.generically_free _ hd _,
      (Double.generically_free _ hd _).complexity,
      Double.fixed _ _, Double.nonlinear (by dsimp [t]; omega) _ _⟩
  · intro i j h
    have := Double.conjugate_parameter (c i) (c j) h
    dsimp only [t] at this
    omega

end Torus
