module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Separating algebraic elements across a nonreduced tensor product

A nilpotent difference of roots vanishes if the derivative at one root
is regular. In characteristic zero a nonzero polynomial relation of
minimal degree provides this derivative on the original domain.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

variable {R S Z : Type*} [CommRing R] [CommRing S] [CommRing Z] [Algebra R S] [Algebra R Z]

private theorem zero_of_regular {a b d : Z} (hr : IsLeftRegular a) (hd : d*b = 0)
    (hu : d ∣ a - b) (hn : IsNilpotent d) : d = 0 := by
  obtain ⟨c,hc⟩ := hu
  obtain ⟨n, hn⟩ := hn
  have he : d^(n+1) = 0 := by rw [pow_succ, hn, zero_mul]
  clear hn
  induction n with
  | zero => simpa only [zero_add, pow_one] using he
  | succ n ih =>
    apply ih
    apply hr
    change a * d^(n+1) = a*0
    rw [mul_zero]
    rw [pow_succ, pow_succ] at he
    rw [pow_succ]
    linear_combination d^n * hd + (d^n*d)*hc + c*he

theorem equal_of_nilpotent_difference {x y : Z} (P : Z[X]) (hx : eval x P = 0)
    (hy : eval y P = 0) (hr : IsLeftRegular (eval x (derivative P)))
    (hn : IsNilpotent (x-y)) : x = y := by
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot (a := x) (p := P)).mpr hx
  rw [hQ, derivative_mul, derivative_X_sub_C, eval_add, eval_mul, eval_mul,
    eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_one, one_mul] at hr
  rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hy
  exact sub_eq_zero.mp (zero_of_regular hr (by linear_combination -hy)
    (sub_dvd_eval_sub x y Q) hn)

private theorem separating_relation [HasUniqueDiv R] [FaithfulSMul R S] {g : S}
    (hg : IsAlgebraic R g) :
    ∃ P : R[X], aeval g P = 0 ∧ aeval g (derivative P) ≠ 0 := by
  obtain ⟨P, hp, he⟩ := hg
  induction P using WellFounded.induction (measure (fun f : R[X] => f.natDegree)).wf with
  | h P ih =>
    by_cases hz : derivative P = 0
    · rw [eq_C_of_derivative_eq_zero hz, aeval_C] at he
      have hh := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R S)).mp he
      exact False.elim (hp (by rw [eq_C_of_derivative_eq_zero hz, hh, map_zero]))
    by_cases h : aeval g (derivative P) = 0
    · exact ih (derivative P) (natDegree_derivative_lt (derivative_ne_zero.mp hz)) hz h
    · exact ⟨P, he, h⟩

theorem algebraic_rigidity [HasUniqueDiv R] [FaithfulSMul R S]
    {g : S} (hg : IsAlgebraic R g) (η ξ : S →ₐ[R] Z) (hr : ∀ a : S, a ≠ 0 → IsLeftRegular (η a))
    (hn : IsNilpotent (η g - ξ g)) : η g = ξ g := by
  obtain ⟨P, he, hd⟩ := separating_relation hg
  apply equal_of_nilpotent_difference (P.map (algebraMap R Z)) _ _ _ hn
  · rw [eval_map_algebraMap, aeval_algHom_apply, he, map_zero]
  · rw [eval_map_algebraMap, aeval_algHom_apply, he, map_zero]
  · rw [derivative_map, eval_map_algebraMap, aeval_algHom_apply]
    exact hr _ hd

end KorasRussell.Cylinders.Linear
