module

public import Torus.Local
public import Mathlib.Algebra.Ring.MinimalAxioms

/-!
# Monic cubic extensions

The ring B[t]/(t³−f) in its unique normal form a + bt + ct².
The evaluation universal property below justifies this presentation.
-/

@[expose] public section
noncomputable section
namespace Torus.Cubic

@[ext] structure Ring3 (f : B) where
  a : B
  b : B
  c : B

namespace Ring3
variable {f : B}

instance : Zero (Ring3 f) := ⟨⟨0,0,0⟩⟩
instance : One (Ring3 f) := ⟨⟨1,0,0⟩⟩
instance : Add (Ring3 f) := ⟨fun p q => ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩⟩
instance : Neg (Ring3 f) := ⟨fun p => ⟨-p.a,-p.b,-p.c⟩⟩
instance : Mul (Ring3 f) := ⟨fun p q =>
  ⟨p.a*q.a+f*(p.b*q.c+p.c*q.b), p.a*q.b+p.b*q.a+f*(p.c*q.c),
    p.a*q.c+p.b*q.b+p.c*q.a⟩⟩

@[simp] theorem zero_a : (0 : Ring3 f).a = 0 := rfl
@[simp] theorem zero_b : (0 : Ring3 f).b = 0 := rfl
@[simp] theorem zero_c : (0 : Ring3 f).c = 0 := rfl
@[simp] theorem one_a : (1 : Ring3 f).a = 1 := rfl
@[simp] theorem one_b : (1 : Ring3 f).b = 0 := rfl
@[simp] theorem one_c : (1 : Ring3 f).c = 0 := rfl
variable (p q : Ring3 f)
@[simp] theorem add_a : (p+q).a = p.a+q.a := rfl
@[simp] theorem add_b : (p+q).b = p.b+q.b := rfl
@[simp] theorem add_c : (p+q).c = p.c+q.c := rfl
@[simp] theorem neg_a : (-p).a = -p.a := rfl
@[simp] theorem neg_b : (-p).b = -p.b := rfl
@[simp] theorem neg_c : (-p).c = -p.c := rfl
theorem mul_a : (p*q).a = p.a*q.a+f*(p.b*q.c+p.c*q.b) := rfl
theorem mul_b : (p*q).b = p.a*q.b+p.b*q.a+f*(p.c*q.c) := rfl
theorem mul_c : (p*q).c = p.a*q.c+p.b*q.b+p.c*q.a := rfl

instance : CommRing (Ring3 f) := by
  apply CommRing.ofMinimalAxioms <;> intros <;> apply Ring3.ext <;>
    simp only [add_a,add_b,add_c,neg_a,neg_b,neg_c,mul_a,mul_b,mul_c,
      one_a,one_b,one_c,zero_a,zero_b,zero_c] <;> ring

def emb (f : B) : B →+* Ring3 f where
  toFun x := ⟨x,0,0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' x y := by apply Ring3.ext <;> simp
  map_mul' x y := by apply Ring3.ext <;> simp [mul_a,mul_b,mul_c]

instance : Algebra ℂ (Ring3 f) := ((emb f).comp (algebraMap ℂ B)).toAlgebra
def incl (f : B) : B →ₐ[ℂ] Ring3 f := { emb f with commutes' := fun _ => rfl }

def t (f : B) : Ring3 f := ⟨0,1,0⟩

@[simp] theorem incl_a (x : B) : (incl f x).a = x := rfl
@[simp] theorem incl_b (x : B) : (incl f x).b = 0 := rfl
@[simp] theorem incl_c (x : B) : (incl f x).c = 0 := rfl
theorem inj (f : B) : Function.Injective (incl f) := fun _ _ h => congrArg a h

instance : Nontrivial (Ring3 f) := (inj f).nontrivial
instance : CharZero (Ring3 f) := Algebra.charZero_of_charZero ℂ _

@[simp] theorem t_a : (t f).a = 0 := rfl
@[simp] theorem t_b : (t f).b = 1 := rfl
@[simp] theorem t_c : (t f).c = 0 := rfl
theorem t_ne (f : B) : t f ≠ 0 := fun h => one_ne_zero (congrArg b h)
theorem t_sq (f : B) : t f ^ 2 = ⟨0,0,1⟩ := by
  apply Ring3.ext <;> simp [sq,mul_a,mul_b,mul_c]
theorem t_cube (f : B) : t f ^ 3 = incl f f := by
  rw [pow_succ,t_sq]
  apply Ring3.ext <;> simp [mul_a,mul_b,mul_c]

theorem normal : incl f p.a + incl f p.b * t f + incl f p.c * t f ^ 2 = p := by
  rw [t_sq]
  apply Ring3.ext <;> simp [mul_a,mul_b,mul_c]

theorem mul_incl (x : B) : incl f x * p = ⟨x*p.a,x*p.b,x*p.c⟩ := by
  apply Ring3.ext <;> simp [mul_a,mul_b,mul_c]

theorem smul_eq (r : ℂ) : r • p = ⟨r • p.a, r • p.b, r • p.c⟩ := by
  simp only [Algebra.smul_def]
  exact mul_incl p _

variable {S : Type} [CommRing S] [Algebra ℂ S]

def eval (g : B →ₐ[ℂ] S) (v : S) (h : v^3 = g f) : Ring3 f →ₐ[ℂ] S where
  toFun p := g p.a + g p.b*v + g p.c*v^2
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by simp only [mul_a,mul_b,mul_c,map_add,map_mul,← h]; ring
  commutes' z := by
    change g (algebraMap ℂ B z) + g 0 * v + g 0 * v^2 = _
    simp

@[simp] theorem eval_incl (g : B →ₐ[ℂ] S) (v : S) (h : v^3 = g f) (x : B) :
    eval g v h (incl f x) = g x := by simp [eval]
@[simp] theorem eval_t (g : B →ₐ[ℂ] S) (v : S) (h : v^3 = g f) :
    eval g v h (t f) = v := by simp [eval]

theorem hom_ext {g h : Ring3 f →ₐ[ℂ] S} (hi : ∀ i, g (incl f (MvPolynomial.X i)) =
    h (incl f (MvPolynomial.X i))) (ht : g (t f) = h (t f)) : g = h := by
  have he : g.comp (incl f) = h.comp (incl f) := MvPolynomial.algHom_ext hi
  have ha (x : B) : g (incl f x) = h (incl f x) := DFunLike.congr_fun he x
  apply AlgHom.ext
  intro z
  rw [← z.normal]
  simp only [map_add,map_mul,map_pow,ha,ht]

end Ring3

open Local
variable {R : Type} [CommRing R] in
def pp (Y Z U : R) := Y*U+Z^3
variable {R : Type} [CommRing R] in
def vv (X Y Z U : R) := X^4*Z+Y*pp Y Z U
variable {R : Type} [CommRing R] in
def ww (X Y Z U : R) := X^12*U-pp Y Z U *
  (vv X Y Z U ^ 2 + X^4*Z*vv X Y Z U + X^8*Z^2)
def P := pp y z u
def V := vv x y z u
def W := ww x y z u
def M := x*V*W
def f := y+M^2
abbrev A := Ring3 f
abbrev Gr := Ring3 (M^2)

theorem relation : y*W+V^3 = x^12*P := by
  unfold W V P ww vv pp
  ring

end Torus.Cubic
