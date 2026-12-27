module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import KorasRussell.RelativeCancellation.Homogeneous.Branches

/-!
# Monomial sections of the two axes

On the section y = z = 0 the second mark is x^(mr-1). On x = z = 0
the first mark is the negative m-th power of y. A polynomial constant
on the root-of-unity orbits of either section descends to that mark.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

universe u
variable {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L] {m r n : ℕ}

omit [CharZero k] in
theorem scaled_coeff (ζ : k) (p : k[X]) (i : ℕ) :
    (p.comp (C ζ * X)).coeff i = p.coeff i * ζ^i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n a =>
    rw [monomial_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      coeff_C_mul_X_pow, coeff_monomial_apply]
    split
    · next h => rw [h]
    · rw [zero_mul]

theorem invariant_expansion {ζ : k} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (p : k[X])
    (h : ∀ a : k, a ≠ 0 → eval a p = eval (ζ*a) p) :
    ∃ q : k[X], p = expand k m q := by
  have he : p = p.comp (C ζ * X) := by
    apply Polynomial.funext
    intro a
    rw [eval_comp, eval_mul, eval_C, eval_X]
    by_cases ha : a = 0
    · rw [ha, mul_zero]
    exact h a ha
  refine ⟨contract m p, ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  rw [coeff_expand hm]
  split
  · next hi => rw [coeff_contract hm.ne', Nat.div_mul_cancel hi]
  · next hi =>
      by_contra hn
      have hh := congrArg (fun q : k[X] => q.coeff i) he
      simp only [scaled_coeff] at hh
      exact hi ((hζ.pow_eq_one_iff_dvd _).mp (mul_left_cancel₀ hn (hh.symm.trans (mul_one _).symm)))

def alongX (k : Type*) [Field k] (n : ℕ) : Cylinder k n →ₐ[k] k[X] :=
  point X 0 0 0

def alongY (k : Type*) [Field k] (n : ℕ) : Cylinder k n →ₐ[k] k[X] :=
  point 0 X 0 0

omit [CharZero k] in
theorem alongX_eval (a : L) (p : Cylinder k n) :
    aeval a (alongX k n p) = point a 0 0 0 p := by
  have he : (aeval a).comp (alongX k n) = point a 0 0 0 := by
    apply point_ext <;> simp [alongX]
  exact DFunLike.congr_fun he p

omit [CharZero k] in
theorem alongY_eval (a : L) (p : Cylinder k n) :
    aeval a (alongY k n p) = point 0 a 0 0 p := by
  have he : (aeval a).comp (alongY k n) = point 0 a 0 0 := by
    apply point_ext <;> simp [alongY]
  exact DFunLike.congr_fun he p

omit [CharZero k] in
theorem power_order {x v : L} (hm : 0 < m) (hr : 0 < r)
    (hx : x ≠ 0) (h : x*v = (x^r)^m) : v = x^(m*r-1) := by
  apply mul_left_cancel₀ hx
  rw [h, ← pow_mul, mul_comm r m, ← pow_succ', Nat.sub_add_cancel (Nat.mul_pos hm hr)]

omit [CharZero k] in
theorem value_on_u (hm : 2 ≤ m) (hr : 2 ≤ r) (φ : Cylinder k n →ₐ[k] L)
    (hu : φ (U k n m) = 0) (hx : φ (x k n) ≠ 0) :
    φ (S k n m r) = φ (x k n)^r ∧ φ (V k n m r) = φ (x k n)^(m*r-1) := by
  have he := congrArg φ (relation k n m r (by omega))
  have hs : φ (S k n m r) = φ (x k n)^r := by rw [value_S, hu, mid, zero_mul, add_zero]
  rw [map_mul, map_add, map_pow, hs, map_mul, hu, zero_mul, add_zero] at he
  exact ⟨hs, power_order (by omega) (by omega) hx he⟩

omit [CharZero k] in
theorem sectionX (hm : 2 ≤ m) (hr : 2 ≤ r) (a : L) (ha : a ≠ 0) :
    let φ := point (k := k) a 0 0 (0 : Fin n → L)
    φ (U k n m) = 0 ∧ φ (S k n m r) = a^r ∧ φ (V k n m r) = a^(m*r-1) := by
  intro φ
  have hu : φ (U k n m) = 0 := by simp [φ, point_U, Model.first, zero_pow (show m ≠ 0 by omega)]
  have he := value_on_u hm hr φ hu (by simpa only [φ,point_x] using ha)
  exact ⟨hu, by simpa only [φ, point_x] using he⟩

omit [CharZero k] in
theorem sectionY (m : ℕ) (hr : 2 ≤ r) (a : L) :
    let φ := point (k := k) 0 a 0 (0 : Fin n → L)
    φ (U k n m) = -a^m ∧ φ (S k n m r) = -a^m*a ∧ φ (V k n m r) = 0 := by
  intro φ
  simp [φ, point_U, point_V _ _ _ _ m r (by omega), point_S, last, mid, Model.first,
    zero_pow (show r ≠ 0 by omega), zero_pow (show r-1 ≠ 0 by omega)]

omit [CharZero k] in
theorem value_on_v (hm : 2 ≤ m) (hr : 2 ≤ r) (φ : Cylinder k n →ₐ[k] L)
    (hu : φ (U k n m) ≠ 0) (hv : φ (V k n m r) = 0) :
    ∃ a : L, a ≠ 0 ∧ φ (U k n m) = -a^m ∧ φ (S k n m r) = -a^m*a := by
  have he := congrArg φ (relation k n m r (by omega))
  rw [map_mul, hv, mul_zero, map_add, map_pow, map_mul, map_pow, eq_comm,
    add_eq_zero_iff_eq_neg] at he
  let a := φ (S k n m r) / φ (U k n m)
  have ha : -a^m = φ (U k n m) := by
    unfold a
    rw [div_pow, he, neg_div, neg_neg, mul_div_cancel_right₀ _ (pow_ne_zero _ hu)]
  have hn : a ≠ 0 := fun h => hu (by rw [← ha,h,zero_pow (show m ≠ 0 by omega),neg_zero])
  exact ⟨a,hn,ha.symm, by rw [ha]; exact (mul_div_cancel₀ _ hu).symm⟩

end KorasRussell.Relative.Homogeneous
