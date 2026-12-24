module

public import Torus.Weights
public import Torus.Reflection
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.FieldSimp

/-!
# Changing the coordinates after inverting x

The substitution σ sends the four independent variables to x,y,v,w.
We keep both source and target polynomial rings, so that specializing
x to zero in either one is unambiguous.
-/

@[expose] public section

noncomputable section
namespace Torus.Local
open MvPolynomial

def x : B := X 0
def y : B := X 1
def z : B := X 2
def u : B := X 3
def p : B := y*u+z^2
def v (e : ℕ) : B := x^e*z+y^2*p
def w (e : ℕ) : B := x^(2*e)*u-2*x^e*y*z*p-y^3*p^2
def σ (e : ℕ) : B →ₐ[ℂ] B := aeval ![x,y,v e,w e]

theorem xn : x ≠ 0 := X_ne_zero _
theorem yn : y ≠ 0 := X_ne_zero _
theorem zn : z ≠ 0 := X_ne_zero _
theorem un : u ≠ 0 := X_ne_zero _

theorem ext {A : Type*} [CommRing A] [Algebra ℂ A] {f g : B →ₐ[ℂ] A}
    (hx : f x = g x) (hy : f y = g y) (hz : f z = g z) (hu : f u = g u) : f = g := by
  apply algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hu

variable (e : ℕ)

@[simp] theorem σx : σ e x = x := aeval_X _ _
@[simp] theorem σy : σ e y = y := aeval_X _ _
@[simp] theorem σz : σ e z = v e := aeval_X _ _
@[simp] theorem σu : σ e u = w e := aeval_X _ _

theorem relation : y*w e + v e ^ 2 = x^(2*e)*p := by
  unfold w v p
  ring

abbrev K := FractionRing B
def ι : B →ₐ[ℂ] K := IsScalarTower.toAlgHom ℂ B K
theorem ι_inj : Function.Injective ι := IsFractionRing.injective B K

/-- Rational inverse in the fraction field of the *source*. -/
theorem σ_inj : Function.Injective (σ e) := by
  let X' := ι x
  let Y' := ι y
  let P' := (Y'*ι u + ι z ^ 2) / X'^(2*e)
  let Z' := (ι z - Y'^2*P') / X'^e
  let U' := (P'-Z'^2)/Y'
  let g : B →ₐ[ℂ] K := aeval ![X',Y',Z',U']
  have hx : X' ≠ 0 := (map_ne_zero_iff ι ι_inj).mpr xn
  have hy : Y' ≠ 0 := (map_ne_zero_iff ι ι_inj).mpr yn
  have gx : g x = X' := aeval_X _ _
  have gy : g y = Y' := aeval_X _ _
  have gz : g z = Z' := aeval_X _ _
  have gu : g u = U' := aeval_X _ _
  have gp : g p = P' := by
    rw [p, map_add, map_mul, map_pow, gy, gu, gz]
    dsimp only [U']
    rw [mul_div_cancel₀ _ hy, sub_add_cancel]
  have gv : g (v e) = ι z := by
    rw [v, map_add, map_mul, map_mul, map_pow, map_pow, gx, gy, gz, gp]
    dsimp only [Z']
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hx), sub_add_cancel]
  have gw : g (w e) = ι u := by
    have H := congrArg g (relation e)
    rw [map_add, map_mul, map_pow, map_mul, map_pow, gy, gv, gx, gp] at H
    dsimp only [P'] at H
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hx)] at H
    exact mul_left_cancel₀ hy (add_right_cancel H)
  have he : g.comp (σ e) = ι :=
    ext (by simp [gx,X']) (by simp [gy,Y']) (by simp [gv]) (by simp [gw])
  intro a b hab
  apply ι_inj
  rw [← he, AlgHom.comp_apply, AlgHom.comp_apply, hab]

theorem vn : v e ≠ 0 := σz e ▸ (map_ne_zero_iff _ (σ_inj e)).mpr zn

/-- Elements expressible after clearing a power of x. -/
def Cleared (S : Subalgebra ℂ B) (a : B) : Prop := ∃ n : ℕ, x^n*a ∈ S

namespace Cleared
variable {S : Subalgebra ℂ B} {a b : B}

theorem of_mem (h : a ∈ S) : Cleared S a := ⟨0, by simpa⟩
theorem mul (ha : Cleared S a) (hb : Cleared S b) : Cleared S (a*b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  exact ⟨i+j, by rw [pow_add, mul_mul_mul_comm]; exact S.mul_mem hi hj⟩
theorem pow (ha : Cleared S a) (n : ℕ) : Cleared S (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact of_mem S.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul ha
theorem add (hx : x ∈ S) (ha : Cleared S a) (hb : Cleared S b) : Cleared S (a+b) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨i+j, ?_⟩
  rw [mul_add, pow_add, mul_assoc, mul_left_comm (x^i), mul_assoc]
  exact S.add_mem (S.mul_mem (S.pow_mem hx _) hi) (S.mul_mem (S.pow_mem hx _) hj)
theorem sub (hx : x ∈ S) (ha : Cleared S a) (hb : Cleared S b) : Cleared S (a-b) := by
  rw [sub_eq_add_neg]
  obtain ⟨j,hj⟩ := hb
  exact add hx ha ⟨j, by rw [mul_neg]; exact S.neg_mem hj⟩
theorem cancel {n : ℕ} (h : Cleared S (x^n*a)) : Cleared S a := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+n, by rw [pow_add, mul_assoc]; exact hi⟩
end Cleared

theorem clear (a : B) : Cleared (σ e).range a := by
  let S := (σ e).range
  have hx : x ∈ S := ⟨x, σx e⟩
  have hy := Cleared.of_mem (S := S) (a := y) ⟨y,σy e⟩
  have hv := Cleared.of_mem (S := S) (a := v e) ⟨z,σz e⟩
  have hw := Cleared.of_mem (S := S) (a := w e) ⟨u,σu e⟩
  have hp : Cleared S p := by
    apply Cleared.cancel (n := 2*e)
    rw [← relation]
    exact Cleared.add hx (hy.mul hw) (hv.pow 2)
  have hz : Cleared S z := by
    apply Cleared.cancel (n := e)
    rw [show x^e*z = v e-y^2*p by rw [v, add_sub_cancel_right]]
    exact Cleared.sub hx hv ((hy.pow 2).mul hp)
  have hu : Cleared S u := by
    apply Cleared.cancel (n := 2*e)
    rw [show x^(2*e)*u = w e + y^3*p^2 + 2*x^e*y*z*p by unfold w; ring]
    have h2 := Cleared.of_mem (S := S) (a := 2) (by exact_mod_cast S.natCast_mem 2)
    exact Cleared.add hx (Cleared.add hx hw ((hy.pow 3).mul (hp.pow 2)))
      ((((h2.mul ((Cleared.of_mem hx).pow e)).mul hy).mul hz).mul hp)
  induction a using MvPolynomial.induction_on with
  | C c => exact Cleared.of_mem (S.algebraMap_mem c)
  | add _ _ h k => exact Cleared.add hx h k
  | mul_X _ i h =>
    apply h.mul
    fin_cases i
    · exact Cleared.of_mem hx
    · exact hy
    · exact hz
    · exact hu

theorem intertwines {D E : Diff B} {c : B}
    (h : ∀ i, σ e (E (X i)) = c * D (σ e (X i))) (a : B) :
    σ e (E a) = c * D (σ e a) := by
  induction a using MvPolynomial.induction_on with
  | C d =>
    rw [← algebraMap_eq, Derivation.map_algebraMap, map_zero, AlgHom.commutes,
      Derivation.map_algebraMap, mul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, mul_add]
  | mul_X a i ha =>
    rw [Diff.prod, map_add, map_mul, map_mul, ha, h, map_mul, Diff.prod]
    ring

theorem pullback {D : Diff B} (hd : LocNil D) (hne : D ≠ 0)
    (dx : D x = 0) (dv : D (v e) = 0) :
    ∃ E : Diff B, LocNil E ∧ E ≠ 0 ∧ E x = 0 ∧ E z = 0 ∧
      ∀ a, D (σ e a) = 0 → E a = 0 := by
  obtain ⟨i,a,ha⟩ := clear e (D y)
  obtain ⟨j,b,hb⟩ := clear e (D (w e))
  change σ e a = _ at ha
  change σ e b = _ at hb
  let E : Diff B := mkDerivation ℂ ![0,x^j*a,0,x^i*b]
  have ex : E x = 0 := mkDerivation_X _ _ _
  have ey : E y = x^j*a := mkDerivation_X _ _ _
  have ez : E z = 0 := mkDerivation_X _ _ _
  have eu : E u = x^i*b := mkDerivation_X _ _ _
  have H (q : B) : σ e (E q) = x^(i+j) * D (σ e q) := by
    apply intertwines
    intro k
    fin_cases k
    · change σ e (E x) = _ * D (σ e x)
      rw [ex, map_zero, σx, dx, mul_zero]
    · change σ e (E y) = _ * D (σ e y)
      rw [ey, map_mul, map_pow, σx, σy, ha, pow_add]
      ring
    · change σ e (E z) = _ * D (σ e z)
      rw [ez, map_zero, σz, dv, mul_zero]
    · change σ e (E u) = _ * D (σ e u)
      rw [eu, map_mul, map_pow, σx, σu, hb, pow_add, mul_assoc]
  have dxn (n : ℕ) : D (x^n) = 0 := by simp [Derivation.leibniz_pow, dx]
  have cn := pow_ne_zero (i+j) xn
  refine ⟨E,?_,?_,ex,ez,?_⟩
  · intro q
    obtain ⟨n,hn⟩ := hd (σ e q)
    have iter (m : ℕ) : σ e (E^[m] q) = x^((i+j)*m) * D^[m] (σ e q) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', H, ih,
          Diff.prod, dxn, zero_mul, zero_add, ← mul_assoc, ← pow_add, Nat.mul_succ, Nat.add_comm]
    exact ⟨n, σ_inj e (by rw [iter, hn, mul_zero, map_zero])⟩
  · intro h
    apply hne
    apply Derivation.ext
    intro q
    obtain ⟨n,r,hr⟩ := clear e q
    change σ e r = _ at hr
    have hh := H r
    rw [h, show (0 : Diff B) r = 0 by rfl, map_zero, hr, Diff.prod, dxn,
      zero_mul, zero_add] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left cn)).resolve_left (pow_ne_zero _ xn)
  · intro q hq
    exact σ_inj e (by rw [H, hq, mul_zero, map_zero])

end Torus.Local
