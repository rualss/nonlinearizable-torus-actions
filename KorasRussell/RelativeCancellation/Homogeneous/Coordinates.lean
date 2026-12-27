module

public import KorasRussell.RelativeCancellation.OpenCancellation
public import Mathlib.Tactic.LinearCombination

/-!
# Coordinates for the homogeneous pair

The ambient ring has an original triple and n free variables. All point
formulas are natural under ring homomorphisms, including specialization
of the free variables.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

open Model

abbrev Cylinder (k : Type*) [CommRing k] (n : ℕ) := MvPolynomial (Fin n) (Three k)

variable {R T : Type*} [CommRing R] [CommRing T]

/-- The monomial middle coordinate. -/
def mid (r : ℕ) (x y u : R) := x^r + u*y

/-- Second coordinate as a polynomial of the triple and the first coordinate. -/
def last (m r : ℕ) (x y z u : R) :=
  u^m * z + x^(r-1) * difference m (mid r x y u) (u*y)

theorem identity (m r : ℕ) (hr : 0 < r) (x y z u : R) :
    x * last m r x y z u = mid r x y u ^ m + first m x y z * u^m := by
  let t := mid r x y u
  have he : difference m t (u*y) * x^r = t^m - u^m * y^m := by
    have hh := geom_sum₂_mul t (u*y) m
    rw [show t - u*y = x^r from add_sub_cancel_right _ _, mul_pow] at hh
    exact hh
  have hx : x * x^(r-1) = x^r := by rw [← pow_succ', Nat.sub_add_cancel hr]
  change x * (u^m*z + x^(r-1) * difference m t (u*y)) = t^m + (x*z-y^m) * u^m
  rw [mul_add, ← mul_assoc x (x ^ _), hx]
  linear_combination he

theorem map_mid (f : R →+* T) (r : ℕ) (x y u : R) :
    f (mid r x y u) = mid r (f x) (f y) (f u) := by simp only [mid, map_add, map_mul, map_pow]

theorem map_first (f : R →+* T) (m : ℕ) (x y z : R) :
    f (first m x y z) = first m (f x) (f y) (f z) := by simp only [first, map_sub, map_mul, map_pow]

theorem map_last (f : R →+* T) (m r : ℕ) (x y z u : R) :
    f (last m r x y z u) = last m r (f x) (f y) (f z) (f u) := by
  simp only [last, difference, map_add, map_sum, map_mul, map_pow, map_mid]

variable {k : Type*} [CommRing k] {n : ℕ} [Algebra k R]

abbrev x (k : Type*) [CommRing k] (n : ℕ) : Cylinder k n := C (X 0)
abbrev y (k : Type*) [CommRing k] (n : ℕ) : Cylinder k n := C (X 1)
abbrev z (k : Type*) [CommRing k] (n : ℕ) : Cylinder k n := C (X 2)

def U (k : Type*) [CommRing k] (n m : ℕ) : Cylinder k n := C (Model.u k m)

def S (k : Type*) [CommRing k] (n m r : ℕ) : Cylinder k n :=
  mid r (x k n) (y k n) (U k n m)

def V (k : Type*) [CommRing k] (n m r : ℕ) : Cylinder k n :=
  C (Model.v m Polynomial.X (X 0 ^ (r-1)))

def speed (k : Type*) [CommRing k] (n m r : ℕ) : Cylinder k n := U k n m * V k n m r

theorem U_eq (k : Type*) [CommRing k] (n m : ℕ) :
    U k n m = first m (x k n) (y k n) (z k n) := map_first C m _ _ _

theorem V_eq (k : Type*) [CommRing k] (n m r : ℕ) (hr : 0 < r) :
    V k n m r = last m r (x k n) (y k n) (z k n) (U k n m) := by
  have he : (X 0 : Three k) * X 0 ^ (r-1) = X 0 ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  unfold V Model.v second secondAt middle
  simp only [Polynomial.aeval_X, map_pow, aeval_X, Matrix.cons_val_zero, he]
  exact map_last C m r _ _ _ _

theorem relation (k : Type*) [CommRing k] (n m r : ℕ) (hr : 0 < r) :
    x k n * V k n m r = S k n m r ^ m + U k n m * U k n m ^ m := by
  rw [V_eq _ _ _ _ hr, identity m r hr, ← U_eq]
  rfl

/-- Evaluation on all coordinates of a cylinder. -/
def point (a b c : R) (l : Fin n → R) : Cylinder k n →ₐ[k] R :=
  aevalTower (aeval ![a,b,c]) l

@[simp] theorem point_x (a b c : R) (l : Fin n → R) :
    point a b c l (x k n) = a := by simp [point, x]

@[simp] theorem point_y (a b c : R) (l : Fin n → R) :
    point a b c l (y k n) = b := by simp [point, y]

@[simp] theorem point_z (a b c : R) (l : Fin n → R) :
    point a b c l (z k n) = c := by simp [point, z]

@[simp] theorem point_X (a b c : R) (l : Fin n → R) (i : Fin n) :
    point (k := k) a b c l (X i) = l i := aevalTower_X _ _ _

theorem point_U (a b c : R) (l : Fin n → R) (m : ℕ) :
    point a b c l (U k n m) = first m a b c := by
  simp [U_eq, first]

theorem point_S (a b c : R) (l : Fin n → R) (m r : ℕ) :
    point a b c l (S k n m r) = mid r a b (first m a b c) := by
  simp [S, mid, point_U]

theorem point_V (a b c : R) (l : Fin n → R) (m r : ℕ) (hr : 0 < r) :
    point a b c l (V k n m r) = last m r a b c (first m a b c) := by
  simp [V_eq _ _ _ _ hr, last, mid, difference, point_U]

end KorasRussell.Relative.Homogeneous
