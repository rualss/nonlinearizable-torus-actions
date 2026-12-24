module

public import Torus.Cubic.Ring
public import Mathlib.Algebra.MvPolynomial.Division

/-! # The polynomial translation on the cylinder

We construct the translation on x ≠ 0 and prove divisibility in the
polynomial ring before specializing. Composing with s ↦ −s makes it an
involution. In particular no denominators remain on the exceptional fibre.
-/

@[expose] public section
noncomputable section
namespace Torus.Cubic

def branch {R : Type} [CommRing R] (x y z u : R) :=
  y + (x * vv x y z u * ww x y z u)^2

namespace Cylinder
open MvPolynomial

abbrev D := MvPolynomial (Fin 5) ℂ
def x : D := X 0
def y : D := X 1
def z : D := X 2
def u : D := X 3
def s : D := X 4
def p := pp y z u
def v := vv x y z u
def w := ww x y z u
def F := branch x y z u
def a := F + x^16*s

theorem xn : x ≠ 0 := X_ne_zero _
theorem rel : y*w + v^3 = x^12*p := by unfold w v p ww vv pp; ring

theorem ext {g h : D →ₐ[ℂ] D} (h₁ : g x = h x) (h₂ : g y = h y)
    (h₃ : g z = h z) (h₄ : g u = h u) (h₅ : g s = h s) : g = h := by
  apply algHom_ext
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅

def Y := y + x^16*s
def P := p + x^4*s*w
def Z := z - s*(x^12*p+Y*w)
def N := w + P*(v^2+x^4*Z*v+x^8*Z^2)

theorem rel' : Y*w + v^3 = x^12*P := by
  unfold Y P
  linear_combination rel

theorem V' : x^4*Z + Y*P = v := by
  have hv : x^4*z + y*p = v := rfl
  unfold Z Y P
  linear_combination hv

theorem regular : x^12 ∣ N := by
  have hd : ¬ x ∣ Y := by
    rintro ⟨b,hb⟩
    let e : D →ₐ[ℂ] ℂ := aeval ![0,1,0,0,0]
    have hx : e x = 0 := aeval_X _ _
    have hy : e y = 1 := aeval_X _ _
    have := congrArg e hb
    simp [Y,hx,hy] at this
  apply (show Prime x from prime_X).pow_dvd_of_dvd_mul_left _ hd
  refine ⟨P-Z^3,?_⟩
  unfold N
  linear_combination rel' + (v^2+x^4*Z*v+x^8*Z^2)*V'

def U := Classical.choose regular
theorem U_eq : N = x^12*U := Classical.choose_spec regular

theorem P' : Y*U + Z^3 = P := by
  apply mul_left_cancel₀ (pow_ne_zero 12 xn)
  have he := U_eq
  unfold N at he
  linear_combination -Y*he + rel' + (v^2+x^4*Z*v+x^8*Z^2)*V'

def tr : D →ₐ[ℂ] D := aeval ![x,Y,Z,U,-s]
@[simp] theorem tx : tr x = x := aeval_X _ _
@[simp] theorem ty : tr y = Y := aeval_X _ _
@[simp] theorem tz : tr z = Z := aeval_X _ _
@[simp] theorem tu : tr u = U := aeval_X _ _
@[simp] theorem ts : tr s = -s := aeval_X _ _
@[simp] theorem tp : tr p = P := by
  change tr (y*u+z^3) = _
  rw [map_add,map_mul,map_pow,ty,tu,tz,P']
@[simp] theorem tv : tr v = v := by
  change tr (x^4*z+y*p) = _
  rw [map_add,map_mul,map_pow,map_mul,tx,tz,ty,tp,V']
@[simp] theorem tw : tr w = w := by
  change tr (x^12*u-p*(v^2+x^4*z*v+x^8*z^2)) = w
  simp only [map_sub,map_mul,map_pow,map_add,tx,tu,tp,tz,tv]
  rw [← U_eq,N,add_sub_cancel_right]
theorem tF : tr F = a := by
  change tr (y+(x*v*w)^2) = y+(x*v*w)^2+x^16*s
  simp only [map_add,map_pow,map_mul,ty,tx,tv,tw]
  unfold Y
  ring

theorem invol : tr.comp tr = AlgHom.id ℂ D := by
  let g := tr.comp tr
  have hx : g x = x := by simp [g]
  have hy : g y = y := by
    change tr (tr y) = y
    rw [ty,Y,map_add,map_mul,map_pow,tx,ts,ty,Y]
    ring
  have hp : g p = p := by
    change tr (tr p) = p
    rw [tp,P,map_add,map_mul,map_mul,map_pow,tx,ts,tw,tp,P]
    ring
  have hz : g z = z := by
    have hv : g v = v := by simp [g]
    change g (x^4*z+y*p) = x^4*z+y*p at hv
    rw [map_add,map_mul,map_mul,map_pow,hx,hy,hp] at hv
    exact mul_left_cancel₀ (pow_ne_zero _ xn) (add_right_cancel hv)
  have hu : g u = u := by
    change g (y*u+z^3) = y*u+z^3 at hp
    rw [map_add,map_mul,map_pow,hy,hz] at hp
    exact mul_left_cancel₀ (show y ≠ 0 from X_ne_zero _) (add_right_cancel hp)
  exact ext hx hy hz hu (by simp)

def translate : D ≃ₐ[ℂ] D := AlgEquiv.ofAlgHom tr tr invol invol
theorem translate_a : translate a = F := by
  rw [← tF]
  exact DFunLike.congr_fun invol F

end Cylinder
end Torus.Cubic
