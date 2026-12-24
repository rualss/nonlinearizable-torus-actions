module

public import Torus.Shear
public import Mathlib.Algebra.MvPolynomial.Funext

/-! # Exact fourth-order calculation for the example

A vector represents the coefficients of r through r⁴, without its
constant term. Each step is related to an actual polynomial automorphism
by divisibility in ℂ[r,a,b].
-/

@[expose] public section
noncomputable section
namespace Torus.Jet.Example
open MvPolynomial

@[ext] structure Vec where
  i : P
  ii : P
  iii : P
  iv : P

def Vec.poly (v : Vec) : P := r*v.i + r^2*v.ii + r^3*v.iii + r^4*v.iv

def Vec.add (v w : Vec) : Vec := ⟨v.i+w.i,v.ii+w.ii,v.iii+w.iii,v.iv+w.iv⟩
def Vec.mul (c : P) (v : Vec) : Vec := ⟨c*v.i,c*v.ii,c*v.iii,c*v.iv⟩

theorem poly_add (v w : Vec) : (v.add w).poly = v.poly + w.poly := by
  unfold Vec.poly Vec.add
  dsimp only
  ring

theorem poly_mul (c : P) (v : Vec) : (v.mul c).poly = c*v.poly := by
  unfold Vec.poly Vec.mul
  dsimp only
  ring

inductive Row | one | two | three | four

def Row.num : Row → ℕ
  | one => 1
  | two => 2
  | three => 3
  | four => 4

def expand (j : Row) (x : P) (v : Vec) : Vec :=
  match j with
  | .one => ⟨x^2,2*x*v.i,v.i^2+2*x*v.ii,2*x*v.iii+2*v.i*v.ii⟩
  | .two => ⟨0,x^3,3*x^2*v.i,3*x*v.i^2+3*x^2*v.ii⟩
  | .three => ⟨0,0,x^4,4*x^3*v.i⟩
  | .four => ⟨0,0,0,x^5⟩

theorem truncate {j k : ℕ} (hj : j+k = 5) {s t w : P}
    (h : r^k ∣ s-t) (h' : r^5 ∣ r^j*t^(j+1)-w) : r^5 ∣ r^j*s^(j+1)-w := by
  have hd := mul_dvd_mul (dvd_refl (r^j)) (h.trans (sub_dvd_pow_sub_pow s t (j+1)))
  rw [← pow_add,hj,mul_sub] at hd
  simpa only [sub_add_sub_cancel] using dvd_add hd h'

theorem valid (j : Row) (x : P) (v : Vec) :
    r^5 ∣ r^j.num*(x+v.poly)^(j.num+1)-(expand j x v).poly := by
  cases j <;> simp only [Row.num,Vec.poly,expand]
  · apply truncate (k := 4) (t := x+r*v.i+r^2*v.ii+r^3*v.iii) rfl
    · exact ⟨v.iv,by ring⟩
    · exact ⟨2*v.i*v.iii+v.ii^2+2*r*v.ii*v.iii+r^2*v.iii^2,by ring⟩
  · apply truncate (k := 3) (t := x+r*v.i+r^2*v.ii) rfl
    · exact ⟨v.iii+r*v.iv,by ring⟩
    · exact ⟨v.i^3+6*x*v.i*v.ii+r*(3*x*v.ii^2+3*v.i^2*v.ii)+3*r^2*v.i*v.ii^2+
        r^3*v.ii^3,by ring⟩
  · apply truncate (k := 2) (t := x+r*v.i) rfl
    · exact ⟨v.ii+r*v.iii+r^2*v.iv,by ring⟩
    · exact ⟨6*x^2*v.i^2+4*r*x*v.i^3+r^2*v.i^4,by ring⟩
  · apply truncate (k := 1) (t := x) rfl
    · exact ⟨v.i+r*v.ii+r^2*v.iii+r^3*v.iv,by ring⟩
    · simp

structure Data where
  A : Vec
  B : Vec

def start : Data := ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩

structure Move where
  j : Row
  c : ℂ
  α : ℂ

def Move.next (m : Move) (v : Data) : Data :=
  let w := (expand m.j (b+C m.c*a) (v.B.add (v.A.mul (C m.c)))).mul (C m.α)
  ⟨v.A.add w,v.B.add (w.mul (-C m.c))⟩

def Move.auto (m : Move) := shear m.j.num (m.j.num+1) m.c m.α

structure Tracks (φ : P ≃ₐ[ℂ] P) (v : Data) : Prop where
  fixed : φ r = r
  A : r^5 ∣ φ a - (a+v.A.poly)
  B : r^5 ∣ φ b - (b+v.B.poly)

theorem Tracks.next {φ : P ≃ₐ[ℂ] P} {v : Data} (h : Tracks φ v) (m : Move) :
    Tracks (m.auto.trans φ) (m.next v) := by
  let l := φ b+C m.c*φ a
  let x := b+C m.c*a
  let u := v.B.add (v.A.mul (C m.c))
  let w := expand m.j x u
  let D := r^m.j.num * (C m.α * l^(m.j.num+1))
  have hl : r^5 ∣ l-(x+u.poly) := by
    dsimp only [l,x,u]
    rw [poly_add,poly_mul]
    convert dvd_add h.B (dvd_mul_of_dvd_right h.A (C m.c)) using 1
    ring
  have hd : r^5 ∣ D-C m.α*w.poly := by
    have hh := dvd_mul_of_dvd_right (hl.trans (sub_dvd_pow_sub_pow _ _ (m.j.num+1)))
      (r^m.j.num)
    convert dvd_mul_of_dvd_right (dvd_add hh (valid m.j x u)) (C m.α) using 1
    dsimp only [D,w]
    ring
  have hc (z : ℂ) : φ (C z) = C z := φ.commutes z
  have ha : (m.auto.trans φ) a = φ a+D := by
    simp [Move.auto,shear,step,delta,h.fixed,D,l,smul_eq_C_mul,hc]
  have hb : (m.auto.trans φ) b = φ b-C m.c*D := by
    simp [Move.auto,shear,step,delta,h.fixed,D,l,smul_eq_C_mul,hc]
  refine ⟨by simp [Move.auto,shear,step,h.fixed],?_,?_⟩
  · change r^5 ∣ _ - (a+(v.A.add (w.mul (C m.α))).poly)
    rw [ha,poly_add,poly_mul]
    convert dvd_add h.A hd using 1
    ring
  · change r^5 ∣ _ - (b+(v.B.add ((w.mul (C m.α)).mul (-C m.c))).poly)
    rw [hb,poly_add,poly_mul,poly_mul]
    convert dvd_sub h.B (dvd_mul_of_dvd_right hd (C m.c)) using 1
    ring

def run (xs : List Move) : P ≃ₐ[ℂ] P := xs.foldl (fun φ m => m.auto.trans φ) (AlgEquiv.refl)
def calcData (xs : List Move) : Data := xs.foldl (fun v m => m.next v) start

theorem tracks (xs : List Move) : Tracks (run xs) (calcData xs) := by
  have H (ys : List Move) (φ : P ≃ₐ[ℂ] P) (v : Data) (hv : Tracks φ v) :
      Tracks (ys.foldl (fun ψ m => m.auto.trans ψ) φ) (ys.foldl (fun w m => m.next w) v) := by
    induction ys generalizing φ v with
    | nil => exact hv
    | cons m ys ih => exact ih _ _ (hv.next m)
  exact H xs _ _ ⟨rfl,by simp [start,Vec.poly],by simp [start,Vec.poly]⟩

end Torus.Jet.Example
