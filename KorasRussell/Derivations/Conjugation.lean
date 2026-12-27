module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import KorasRussell.Derivations.Distribution
public import KorasRussell.Derivations.Flow

/-!
# Transport of a distribution by polynomial flows

For a fixed relation we transport the coefficients and arguments together.
All derivatives of the resulting polynomial at zero vanish when the
distribution is involutive. Its first derivative detects the commutator.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

section Transport

/-- Pull a field back by an automorphism. -/
def pull (e : B ≃ₐ[k] B) (V : Derivation k B B) : Derivation k B B where
  toLinearMap := e.symm.toLinearMap.comp (V.toLinearMap.comp e.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [smul_eq_mul]

omit [CharZero k] in
@[simp]
theorem pull_apply (e : B ≃ₐ[k] B) (V : Derivation k B B) (x : B) :
    pull e V x = e.symm (V (e x)) := rfl

omit [CharZero k] in
theorem pull_iterate (e : B ≃ₐ[k] B) (V : Derivation k B B) (x : B) (n : ℕ) :
    (pull e V)^[n] x = e.symm (V^[n] (e x)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pull_apply, e.apply_symm_apply,
      Function.iterate_succ_apply']

omit [CharZero k] in
theorem LocallyNilpotent.pullback {V : Derivation k B B} (h : LocallyNilpotent V)
    (e : B ≃ₐ[k] B) : LocallyNilpotent (pull e V) := by
  intro x
  obtain ⟨n, hn⟩ := h (e x)
  exact ⟨n, by rw [pull_iterate, hn, map_zero]⟩

/-- Apply a derivation to the coefficients of a polynomial in time. -/
def coeffDer (E : Derivation k B B) : Derivation k B[X] B[X] :=
  PolynomialModule.equivPolynomialSelf.compDer E.mapCoeffs

omit [CharZero k] in
theorem coeffDer_apply (E : Derivation k B B) (p : B[X]) (i : ℕ) :
    (coeffDer E p).coeff i = E (p.coeff i) := rfl

omit [CharZero k] in
theorem coeffDer_monomial (E : Derivation k B B) (n : ℕ) (x : B) :
    coeffDer E (monomial n x) = monomial n (E x) := by
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  simp only [coeffDer_apply, coeff_monomial_apply, apply_ite E, map_zero]

omit [CharZero k] in
theorem eval_coeffDer (E : Derivation k B B) (p : B[X]) {a : B} (ha : E a = 0) :
    eval a (coeffDer E p) = E (eval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, eval_add, map_add, hp, hq]
  | monomial n x =>
    rw [coeffDer_monomial, eval_monomial, eval_monomial, E.leibniz,
      E.leibniz_pow, ha, smul_zero, smul_zero, smul_zero, zero_add, smul_eq_mul, mul_comm]

omit [CharZero k] in
theorem derivative_coeffDer (E : Derivation k B B) (p : B[X]) :
    derivative (coeffDer E p) = coeffDer E (derivative p) := by
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  simp [coeff_derivative, coeffDer_apply, smul_eq_mul, mul_comm]

end Transport

variable {ι : Type*} [Fintype ι] {D E : Derivation k B B}
variable {S : Set (Derivation k B B)} {x c : ι → B}

namespace LocallyNilpotent

variable (hn : LocallyNilpotent D)

/-- The finite pairing with coefficients and arguments moved by the same flow. -/
def movedTest (E : Derivation k B B) (x c : ι → B) : B[X] :=
  ∑ i, hn.flow (c i) * coeffDer E (hn.flow (x i))

theorem movedTest_eval (E : Derivation k B B) (x c : ι → B) (t : k) :
    eval (algebraMap k B t) (hn.movedTest E x c) =
      hn.timeEquiv t (test x c (pull (hn.timeEquiv t) E)) := by
  rw [movedTest, test, map_sum, eval_finsetSum]
  apply Fintype.sum_congr
  intro i
  rw [eval_mul, eval_coeffDer E _ (E.map_algebraMap t), map_mul, pull_apply,
    AlgEquiv.apply_symm_apply]
  rfl

theorem movedTest_zero (E : Derivation k B B) (x c : ι → B) :
    eval 0 (hn.movedTest E x c) = test x c E := by
  rw [movedTest, test, eval_finsetSum]
  apply Fintype.sum_congr
  intro i
  rw [eval_mul, eval_coeffDer E _ (map_zero E), hn.eval_zero_flow, hn.eval_zero_flow]

theorem movedTest_derivative (E : Derivation k B B) (x c : ι → B) :
    derivative (hn.movedTest E x c) =
      hn.movedTest E (Sum.elim x (D ∘ x)) (Sum.elim (D ∘ c) c) := by
  simp only [movedTest, derivative_sum, derivative_mul, derivative_coeffDer, derivative_flow,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Finset.sum_add_distrib]

theorem movedTest_vanish (hs : Involutive S) (hD : D ∈ S) (hE : E ∈ S)
    (hx : Vanishes S x c) : hn.movedTest E x c = 0 := by
  apply jets_ext k
  intro n
  rw [iterate_map_zero, eval_zero]
  induction n generalizing ι with
  | zero => exact (hn.movedTest_zero E x c).trans (hx E hE)
  | succ n ih =>
    rw [Function.iterate_succ_apply, hn.movedTest_derivative]
    exact ih (hx.differentiate hs hD)

theorem pull_mem_distribution (hs : Involutive (distribution S)) (hD : D ∈ distribution S)
    (hE : E ∈ distribution S) (t : k) : pull (hn.timeEquiv t) E ∈ distribution S := by
  intro n x c hx
  have hh : Vanishes (distribution S) x c := fun _ h => hx.extend h
  apply (hn.timeEquiv t).injective
  rw [← hn.movedTest_eval, hn.movedTest_vanish hs hD hE hh, eval_zero, map_zero]

theorem bracket_mem_of_forall_pull [IsDomain B]
    (h : ∀ t : k, pull (hn.timeEquiv t) E ∈ distribution S) : ⁅D, E⁆ ∈ distribution S := by
  intro n x c hx
  have hp : hn.movedTest E x c = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (algebraMap k B).injective).mono
    rintro _ ⟨t, rfl⟩
    change eval (algebraMap k B t) (hn.movedTest E x c) = 0
    rw [hn.movedTest_eval, hx.extend (h t), map_zero]
  have h₀ := hn.movedTest_zero E x c
  rw [hp, eval_zero] at h₀
  have h₁ := hn.movedTest_zero E (Sum.elim x (D ∘ x)) (Sum.elim (D ∘ c) c)
  rw [← hn.movedTest_derivative, hp, derivative_zero, eval_zero] at h₁
  have hh := test_derivative x c D E
  rw [← h₀, ← h₁, map_zero, zero_add] at hh
  exact hh.symm

end LocallyNilpotent
end KorasRussell.LND
