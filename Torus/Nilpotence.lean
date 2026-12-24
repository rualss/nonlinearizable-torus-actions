module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Locally nilpotent derivations

The leading nonzero iterate of a product is computed directly from Pascal's
identity. This gives additivity of the order, including for nonreduced
weight filtrations on the original ring whenever the ring is a domain.
-/

@[expose] public section

noncomputable section
namespace Torus

abbrev Diff (A : Type*) [CommRing A] [Algebra ℂ A] := Derivation ℂ A A

variable {A : Type*} [CommRing A] [Algebra ℂ A]
def NilAt (D : Diff A) (x : A) := ∃ k : ℕ, D^[k] x = 0
def LocNil (D : Diff A) := ∀ x, NilAt D x

namespace Diff
variable (D : Diff A) {x y : A}

theorem prod (x y : A) : D (x*y) = D x*y + x*D y := by
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm y]

theorem iter_zero (k : ℕ) : D^[k] 0 = 0 := Function.iterate_fixed D.map_zero k

theorem iter_add (n : ℕ) (x y : A) : D^[n] (x+y) = D^[n] x + D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_add]

theorem iter_const (hx : D x = 0) (k : ℕ) (y : A) : D^[k] (x*y) = x * D^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, prod, hx, zero_mul, zero_add]

theorem iter_after {m n : ℕ} (hm : D^[m] x = 0) (h : m ≤ n) : D^[n] x = 0 := by
  rw [← Nat.sub_add_cancel h, Function.iterate_add_apply, hm, iter_zero]

theorem top_prod (m n : ℕ) (x y : A) (hx : D^[m+1] x = 0) (hy : D^[n+1] y = 0) :
    D^[m+n] (x*y) = ((m+n).choose m : A) * D^[m] x * D^[n] y := by
  induction m generalizing n x y with
  | zero => simpa using iter_const D (x := x) hx n y
  | succ m hm =>
    induction n generalizing x y with
    | zero =>
      rw [mul_comm x y, Nat.add_zero, iter_const D (x := y) hy]
      simp [mul_comm]
    | succ n hn =>
      rw [Nat.succ_add, Function.iterate_succ_apply, prod, iter_add,
        hm (n+1) (D x) y (by rwa [Function.iterate_succ_apply] at hx) hy]
      have hn' := hn x (D y) hx (by rwa [Function.iterate_succ_apply] at hy)
      rw [Nat.succ_add] at hn'
      erw [hn']
      erw [Nat.choose_succ_succ (m+(n+1)) m]
      simp only [Function.iterate_succ_apply, Nat.cast_add]
      simp only [Nat.succ_eq_add_one, Nat.add_assoc]
      ring

end Diff

namespace NilAt
variable {D : Diff A} {x y : A}

theorem of_killed (h : D x = 0) : NilAt D x := ⟨1,h⟩

theorem add (hx : NilAt D x) (hy : NilAt D y) : NilAt D (x+y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  exact ⟨m+n, by rw [Diff.iter_add, Diff.iter_after D hm (Nat.le_add_right m n),
    Diff.iter_after D hn (Nat.le_add_left n m), zero_add]⟩

theorem mul (hx : NilAt D x) (hy : NilAt D y) : NilAt D (x*y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n, ?_⟩
  rw [Diff.top_prod D m n x y (Diff.iter_after D hm (Nat.le_succ m))
    (Diff.iter_after D hn (Nat.le_succ n)), hm, mul_zero, zero_mul]

end NilAt

namespace LocNil
variable {D : Diff A} (h : LocNil D)
include h

open scoped Classical in
/-- Order of the last nonzero iterate, normalized to zero at zero. -/
def order (h : LocNil D) (x : A) := Nat.find (h x) - 1

theorem top (x : A) : D^[h.order x+1] x = 0 := by
  classical
  exact Diff.iter_after D (Nat.find_spec (h x)) (by unfold order; omega)

theorem nonzero {x : A} (hx : x ≠ 0) : D^[h.order x] x ≠ 0 := by
  classical
  intro he
  have hn := Nat.find_min' (h x) he
  have hk : Nat.find (h x) = 0 := by unfold order at hn; omega
  have := Nat.find_spec (h x)
  rw [hk] at this
  exact hx this

theorem unique {x : A} {n : ℕ} (hn : D^[n] x ≠ 0) (hs : D^[n+1] x = 0) :
    h.order x = n := by
  classical
  have h₁ := Nat.find_min' (h x) hs
  have h₂ : ¬Nat.find (h x) ≤ n := fun hl =>
    hn (Diff.iter_after D (Nat.find_spec (h x)) hl)
  unfold order
  omega

theorem zero_iff (x : A) : h.order x = 0 ↔ D x = 0 := by
  classical
  constructor
  · intro hx
    have := h.top x
    rw [hx] at this
    exact this
  · intro hx
    have := Nat.find_min' (h x) (show D^[1] x = 0 from hx)
    unfold order
    omega

theorem drop {x : A} (hx : D x ≠ 0) : h.order x = h.order (D x)+1 := by
  apply h.unique
  · rw [Function.iterate_succ_apply]; exact h.nonzero hx
  · rw [Function.iterate_succ_apply]; exact h.top (D x)

variable [IsDomain A] [CharZero A]

theorem order_mul {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) :
    h.order (x*y) = h.order x + h.order y := by
  have H := Diff.top_prod D _ _ x y (h.top x) (h.top y)
  apply h.unique
  · rw [H]
    exact mul_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right _ _)).ne')
      (h.nonzero hx)) (h.nonzero hy)
  · rw [Function.iterate_succ_apply', H, Diff.prod, Diff.prod,
      show D (↑((h.order x + h.order y).choose (h.order x))) = 0 by
        simp,
      ← Function.iterate_succ_apply' D, h.top, ← Function.iterate_succ_apply' D, h.top]
    simp

theorem factors {x y : A} (hx : x ≠ 0) (hy : y ≠ 0) (he : D (x*y) = 0) :
    D x = 0 ∧ D y = 0 := by
  rw [← h.zero_iff, h.order_mul hx hy, Nat.add_eq_zero_iff, h.zero_iff, h.zero_iff] at he
  exact he

theorem order_pow {x : A} (hx : x ≠ 0) (n : ℕ) : h.order (x^n) = n * h.order x := by
  induction n with
  | zero => simp [h.zero_iff]
  | succ n ih => rw [pow_succ, h.order_mul (pow_ne_zero _ hx) hx, ih, Nat.succ_mul]

theorem order_dvd {x y : A} (hy : y ≠ 0) (hd : x ∣ y) : h.order x ≤ h.order y := by
  obtain ⟨w,rfl⟩ := hd
  rw [h.order_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Nat.le_add_right _ _

theorem killed_of_dvd {x : A} (hd : x ∣ D x) : D x = 0 := by
  by_contra hn
  have := h.order_dvd hn hd
  exact (h.drop hn).not_lt (Nat.lt_succ_of_le this)

end LocNil

open MvPolynomial
variable {σ : Type*}

theorem nil_on_generators (D : Diff (MvPolynomial σ ℂ))
    (h : ∀ i, NilAt D (X i)) : LocNil D := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => exact NilAt.of_killed (D.map_algebraMap c)
  | add p q hp hq => exact hp.add hq
  | mul_X p i hp => exact hp.mul (h i)

theorem pderiv_nil (i : σ) : LocNil (pderiv i : Diff (MvPolynomial σ ℂ)) := by
  apply nil_on_generators
  intro j
  by_cases hj : j = i
  · subst j
    exact ⟨2, by simp [Function.iterate_succ_apply]⟩
  · exact NilAt.of_killed (pderiv_X_of_ne hj)

/-- Transport a derivation along an algebra equivalence. -/
def transport (j : MvPolynomial σ ℂ ≃ₐ[ℂ] A) (D : Diff (MvPolynomial σ ℂ)) : Diff A where
  toLinearMap := j.toLinearMap.comp (D.toLinearMap.comp j.symm.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' x y := by simp [D.leibniz]

theorem partial_at (j : MvPolynomial σ ℂ ≃ₐ[ℂ] A) (i : σ) :
    ∃ D : Diff A, LocNil D ∧ D ≠ 0 ∧ ∀ k, k ≠ i → D (j (X k)) = 0 := by
  let D := transport j (pderiv i)
  have he : Function.Semiconj j (pderiv i) D :=
    fun p => by change j (pderiv i p) = j (pderiv i (j.symm (j p))); rw [j.symm_apply_apply]
  refine ⟨D, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨p,rfl⟩ := j.surjective x
    obtain ⟨n,hn⟩ := pderiv_nil i p
    exact ⟨n, by rw [← he.iterate_right n p, hn, map_zero]⟩
  · intro h
    have H := he (X i)
    rw [h, pderiv_X_self, map_one] at H
    exact one_ne_zero (j.injective (by simpa using H : j 1 = j 0))
  · intro k hk
    rw [← he (X k), pderiv_X_of_ne hk, map_zero]

end Torus
