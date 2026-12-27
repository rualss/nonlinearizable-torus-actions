module

public import KorasRussell.Transport.Density
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Topology.Algebra.Polynomial

/-!
# First and second coefficients of a polynomial path

All calculations take place in the polynomial ring in the perturbation.
Dividing by the perturbation means removing the zero constant term.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Jet
open Polynomial Filter Topology

variable {R : Type*} [CommRing R]

def dot (p : R[X]) : R := p.coeff 1
def second (p : R[X]) : R := p.coeff 2

@[simp] theorem dot_C (a : R) : dot (C a) = 0 := by simp [dot]
@[simp] theorem dot_zero : dot (0 : R[X]) = 0 := by simp [dot]
@[simp] theorem dot_one : dot (1 : R[X]) = 0 := by rw [← map_one (C : R →+* R[X]), dot_C]
@[simp] theorem dot_X : dot (X : R[X]) = 1 := by simp [dot]

@[simp] theorem dot_add (p q : R[X]) : dot (p+q) = dot p + dot q := by simp [dot]
@[simp] theorem dot_sub (p q : R[X]) : dot (p-q) = dot p - dot q := by simp [dot]
@[simp] theorem dot_neg (p : R[X]) : dot (-p) = -dot p := by simp [dot]

theorem dot_mul (p q : R[X]) : dot (p*q) = eval 0 p * dot q + dot p * eval 0 q := by
  simp [dot, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_zero_eq_eval_zero]

@[simp] theorem dot_C_mul (a : R) (p : R[X]) : dot (C a*p) = a*dot p := by simp [dot_mul]

@[simp] theorem dot_mul_C (p : R[X]) (a : R) : dot (p*C a) = dot p*a := by simp [dot_mul]

@[simp] theorem dot_sq (p : R[X]) : dot (p^2) = 2*eval 0 p * dot p := by
  rw [sq,dot_mul]
  ring

theorem dot_pow (p : R[X]) (n : ℕ) :
    dot (p^n) = n*eval 0 p^(n-1)*dot p := by
  have he (f : R[X]) : dot f = eval 0 (derivative f) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    simp [dot]
  rw [he, derivative_pow, eval_mul, eval_mul, eval_C, eval_pow, ← he]

@[simp] theorem second_C (a : R) : second (C a) = 0 := by simp [second]
@[simp] theorem second_X : second (X : R[X]) = 0 := by simp [second, coeff_X]
@[simp] theorem second_add (p q : R[X]) : second (p+q) = second p + second q := by simp [second]
@[simp] theorem second_sub (p q : R[X]) : second (p-q) = second p - second q := by simp [second]
@[simp] theorem second_neg (p : R[X]) : second (-p) = -second p := by simp [second]

theorem second_mul (p q : R[X]) :
    second (p*q) = eval 0 p * second q + dot p * dot q + second p * eval 0 q := by
  simp [second, dot, coeff_mul, Finset.Nat.antidiagonal_succ, coeff_zero_eq_eval_zero, add_assoc]

@[simp] theorem second_C_mul (a : R) (p : R[X]) : second (C a*p) = a*second p := by
  simp [second_mul]

@[simp] theorem second_sq (p : R[X]) : second (p^2) = 2*eval 0 p * second p + dot p ^ 2 := by
  rw [sq,second_mul]
  ring

@[simp] theorem head_tail (p : R[X]) : eval 0 p.divX = dot p := by
  rw [← coeff_zero_eq_eval_zero, coeff_divX]
  rfl

@[simp] theorem dot_tail (p : R[X]) : dot p.divX = second p := coeff_divX

theorem expand (p : R[X]) (a : R) :
    eval a p = eval 0 p + a * eval a p.divX := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [eval_add, eval_mul, eval_C, eval_X, coeff_zero_eq_eval_zero, add_comm]

theorem tail_at (p : R[X]) (h : eval 0 p = 0) {a b : R} (ha : b*a=1) :
    eval a p.divX = b*eval a p := by
  rw [expand p a, h, zero_add, ← mul_assoc, ha, one_mul]

def path (a b c : R) := C a + X*C b + X^2*C c

@[simp] theorem head_path (a b c : R) : eval 0 (path a b c) = a := by simp [path]
@[simp] theorem dot_path (a b c : R) : dot (path a b c) = b := by simp [path]
@[simp] theorem second_path (a b c : R) : second (path a b c) = c := by simp [path,second_mul]

theorem path_eval (a b c t : R) : eval t (path a b c) = a + t*b + t^2*c := by
  simp only [path, eval_add, eval_mul, eval_X, eval_C, eval_pow]

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem limit {t : R} (ht : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (p : R[X]) :
    Tendsto (fun n : ℕ => eval (t^n) p) atTop (𝓝 (eval 0 p)) :=
  (p.continuous.tendsto 0).comp ht

theorem linear_limit {t s : R} (ht : Tendsto (fun n : ℕ => t^n) atTop (𝓝 0)) (hs : s*t=1)
    (p : R[X]) (h : eval 0 p = 0) :
    Tendsto (fun n : ℕ => s^n * eval (t^n) p) atTop (𝓝 (dot p)) := by
  simpa only [head_tail, tail_at p h (Stable.powers_unit hs _)] using limit ht p.divX

end KorasRussell.Jet
