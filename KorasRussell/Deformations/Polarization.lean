module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.Ring

/-!
# Polarization in two letters

The linear span of the powers of y + a z as a varies contains each
monomial of the same degree. We test by linear forms and extract the
desired coefficient of a polynomial in a single scalar.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open Polynomial

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]

theorem powers_span (W : Submodule k R) (y z w : R) (i j : ℕ)
    (h : ∀ a : k, (a • z + y)^(i+j) * w ∈ W) :
    z^i * y^j * w ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro f hf
  let n := i+j
  let u (r : ℕ) := z^r*y^(n-r)*(n.choose r : R)*w
  let P : Polynomial k := ∑ r ∈ Finset.range (n+1), C (f (u r)) * X^r
  have he (a : k) : P.eval a = f ((a • z + y)^n * w) := by
    rw [add_pow,Finset.sum_mul,map_sum]
    simp only [P,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_pow,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_smul,smul_eq_mul,mul_comm]
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  have hp : P = 0 := by
    apply Polynomial.funext
    intro a
    rw [he,eval_zero]
    exact (Submodule.mem_dualAnnihilator f).mp hf _ (h a)
  have hc : P.coeff i = f (u i) := by
    have hi : i ∈ Finset.range (n+1) := Finset.mem_range.mpr (by unfold n; omega)
    rw [show P = _ from rfl,finsetSum_coeff,Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro r _ hne
      rw [coeff_C_mul_X_pow,ite_eq_right (Ne.symm hne)]
  have hn : n-i=j := Nat.add_sub_cancel_left _ _
  have hu : u i = n.choose i • (z^i*y^j*w) := by
    unfold u
    rw [hn,nsmul_eq_mul]
    ring
  rw [hp,coeff_zero,hu,map_nsmul,nsmul_eq_mul] at hc
  exact (mul_eq_zero.mp hc.symm).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (by unfold n; omega : i ≤ n)).ne')

end KorasRussell.Deformations
