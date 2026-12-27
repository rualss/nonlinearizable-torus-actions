module

public import KorasRussell.CyclicCovers.Localization
public import KorasRussell.CyclicCovers.Comparison
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic.NormNum

/-!
# Transcendence degrees of the threefold and its cylinder

In the linear presentation over k[x,z,t] the coefficient algebra injects
and the entire extension is algebraic. A nonzero relation for any element
is obtained by clearing a power of x.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell

open PolynomialCover

private theorem algebraic_cover {k : Type*} [Field k] (p q d : ℕ) {Q : k[X]} (hQ : Q ≠ 0) :
    Algebra.IsAlgebraic (Axes k) (Coordinate p q d Q) := by
  constructor
  intro a
  obtain ⟨n, c, hc⟩ := clear a
  let r := parameterMap k Q
  have hr : r ≠ 0 := (map_ne_zero_iff _ (parameterMap_injective k)).mpr hQ
  refine ⟨C (r^n) * X + C (-c), ?_, ?_⟩
  · intro h
    have hu := natDegree_linear (b := -c) (pow_ne_zero n hr)
    rw [h, natDegree_zero] at hu
    exact zero_ne_one hu
  · rw [map_add, map_mul, aeval_C, aeval_X, aeval_C, map_pow, map_neg, ← hc, mul_comm]
    exact add_neg_cancel _

/-- Transcendence degree of the ordinary four-variable quotient. -/
theorem kr_trdeg (k : Type*) [Field k] (p q d : ℕ) (hp : 0 < p) :
    Algebra.trdeg k (KR k p q d) = 3 := by
  have : IsDomain (Coordinate p q d (X : k[X])) := domain q d hp X_ne_zero
  have : FaithfulSMul (Axes k) (Coordinate p q d (X : k[X])) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (inclusion_injective p q d X_ne_zero)
  have := algebraic_cover p q d (X_ne_zero (R := k))
  rw [(specialization k p q d).trdeg_eq, ← trdeg_add_eq k (Axes k),
    trdeg_eq_zero (R := Axes k), add_zero, ← trdeg_add_eq k k[X],
    Polynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain]
  norm_num

/-- Adjoining the original cylinder variable gives transcendence degree four. -/
theorem cylinder_trdeg (k : Type*) [Field k] (p q d : ℕ) (hp : 0 < p) :
    Algebra.trdeg k (Polynomial (KR k p q d)) = 4 := by
  have : IsDomain (Coordinate p q d (X : k[X])) := domain q d hp X_ne_zero
  have : IsDomain (KR k p q d) :=
    Function.Injective.isDomain (specialization k p q d) (specialization k p q d).injective
  rw [← trdeg_add_eq k (KR k p q d), kr_trdeg k p q d hp, Polynomial.trdeg_of_isDomain]
  norm_num

end KorasRussell
