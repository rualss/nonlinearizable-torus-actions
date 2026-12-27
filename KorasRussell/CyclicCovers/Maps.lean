module

public import KorasRussell.CyclicCovers.Pullback
public import Mathlib.Tactic.Ring

/-! # Universal properties of the two presentations -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K B R : Type*} [CommRing K] [CommRing B] [CommRing R] [Algebra K B] [Algebra K R]

/-- Evaluate extra variables, extending a given map on the coefficients. -/
def extend {σ : Type*} (i : B →ₐ[K] R) (v : σ → R) :
    MvPolynomial σ B →ₐ[K] R where
  __ := MvPolynomial.eval₂Hom i.toRingHom v
  commutes' c := by
    change MvPolynomial.eval₂Hom i.toRingHom v (algebraMap K (MvPolynomial σ B) c) = _
    rw [MvPolynomial.algebraMap_apply, MvPolynomial.eval₂Hom_C]
    exact i.commutes c

@[simp] theorem extend_C {σ : Type*} (i : B →ₐ[K] R) (v : σ → R) (c : B) :
    extend i v (MvPolynomial.C c) = i c :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] theorem extend_X {σ : Type*} (i : B →ₐ[K] R) (v : σ → R) (j : σ) :
    extend i v (MvPolynomial.X j) = v j :=
  MvPolynomial.eval₂Hom_X' _ _ _

namespace Pullback

variable (Q : K[X]) (x : B)

theorem rel : aeval (parameter Q x) Q = base Q x x := by
  let F := Q.map (algebraMap K B) - C x
  have he : aeval (AdjoinRoot.root F) (Q.map (algebraMap K B) - C x) = 0 := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self
  rw [aeval_sub, aeval_C, sub_eq_zero, aeval_map_algebraMap] at he
  exact he

variable (i : B →ₐ[K] R) (r : R) (h : aeval r Q = i x)

/-- A map out of the pullback is determined by the image of the parameter
and the homomorphism on the original ring. -/
def lift : Pullback Q x →ₐ[K] R :=
  AdjoinRoot.liftAlgHom _ i r (by
    rw [eval₂_sub, eval₂_C, eval₂_map, sub_eq_zero]
    have hcomp : i.toRingHom.comp (algebraMap K B) = algebraMap K R := RingHom.ext i.commutes
    rw [AlgHom.toRingHom_eq_coe] at hcomp
    rw [hcomp]
    exact h)

@[simp] theorem lift_parameter :
    lift Q x i r h (parameter Q x) = r :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem lift_base (b : B) :
    lift Q x i r h (base Q x b) = i b :=
  AdjoinRoot.liftAlgHom_of _ _ _ _ b

theorem hom_ext {f g : Pullback Q x →ₐ[K] R}
    (hbase : f.comp (base Q x) = g.comp (base Q x))
    (hu : f (parameter Q x) = g (parameter Q x)) : f = g :=
  AdjoinRoot.algHom_ext' hbase hu

end Pullback

namespace Coordinate

variable (p q d : ℕ) (Q : K[X])

/-- The parameter before adding free variables. -/
def param : Coordinate p q d Q := axis p q d Q X

def y : Coordinate p q d Q := AdjoinRoot.root _
def z : Coordinate p q d Q := AdjoinRoot.of _ (MvPolynomial.X 0)
def t : Coordinate p q d Q := AdjoinRoot.of _ (MvPolynomial.X 1)

theorem eval_param (P : K[X]) :
    aeval (param p q d Q) P = axis p q d Q P := by
  have he : aeval (param p q d Q) = IsScalarTower.toAlgHom K K[X] (Coordinate p q d Q) :=
    Polynomial.algHom_ext (aeval_X _)
  rw [he]
  rfl

theorem rel :
    aeval (param p q d Q) Q + aeval (param p q d Q) Q ^ d * y p q d Q +
      z p q d Q ^ p + t p q d Q ^ q = 0 := by
  have he := AdjoinRoot.eval₂_root (equation p q d Q)
  conv_lhs at he => arg 3; unfold equation
  rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, map_pow, map_add, map_add,
    map_pow, map_pow] at he
  rw [eval_param]
  unfold y z t
  change AdjoinRoot.of (equation p q d Q) (parameterMap K Q) +
    AdjoinRoot.of (equation p q d Q) (parameterMap K Q) ^ d * _ + _ + _ = 0
  exact (by ac_rfl : _ = _).trans he

variable (a b c s : R) (h : aeval a Q + aeval a Q ^ d * b + c ^ p + s ^ q = 0)

/-- Map the four generators of a polynomial cover to any solution of the
equation in a commutative algebra. -/
def lift : Coordinate p q d Q →ₐ[K] R :=
  AdjoinRoot.liftAlgHom _ (extend (aeval a) ![c, s]) b (by
    rw [equation, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C,
      map_pow, map_add, map_add, map_pow, map_pow]
    simp only [parameterMap, AlgHom.coe_toRingHom, extend_C, extend_X]
    exact (by ac_rfl : _ = _).trans h)

@[simp] theorem lift_param : lift p q d Q a b c s h (param p q d Q) = a := by
  change lift p q d Q a b c s h (AdjoinRoot.of _ (MvPolynomial.C X)) = a
  rw [lift, AdjoinRoot.liftAlgHom_of, extend_C, aeval_X]

@[simp] theorem lift_y : lift p q d Q a b c s h (y p q d Q) = b :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

@[simp] theorem lift_z : lift p q d Q a b c s h (z p q d Q) = c := by
  rw [lift, z, AdjoinRoot.liftAlgHom_of, extend_X]
  rfl

@[simp] theorem lift_t : lift p q d Q a b c s h (t p q d Q) = s := by
  rw [lift, t, AdjoinRoot.liftAlgHom_of, extend_X]
  rfl

variable {p q d Q}

theorem hom_ext {f g : Coordinate p q d Q →ₐ[K] R}
    (hu : f (param p q d Q) = g (param p q d Q)) (hy : f (y p q d Q) = g (y p q d Q))
    (hz : f (z p q d Q) = g (z p q d Q)) (ht : f (t p q d Q) = g (t p q d Q)) :
    f = g := by
  apply AdjoinRoot.algHom_ext' _ hy
  apply MvPolynomial.algHom_ext'
  · exact Polynomial.algHom_ext hu
  · intro j
    fin_cases j
    · exact hz
    · exact ht

end Coordinate
end KorasRussell.PolynomialCover
