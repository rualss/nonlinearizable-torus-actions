module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.Algebra

/-!
# Comparing a polynomial factor on a transverse line

The indeterminate in this module is a homothety parameter. A polynomial
with constant nonzero residue has only factors with constant nonzero
residue. Removing the powers of a prime before this observation retains
one more order than the order of the constant coefficient.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

variable {R L : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [CommRing L] [IsDomain L]

omit [IsDomain R] [UniqueFactorizationMonoid R] in
theorem factor_constant_residue (π : R →+* L) {A G : R[X]} {g : R}
    (hG : G.map π = C (π g)) (hg : π g ≠ 0) (h : A ∣ G) :
    π (eval 1 A - eval 0 A) = 0 := by
  have hd : A.map π ∣ C (π g) := hG ▸ map_dvd (mapRingHom π) h
  have he := eq_C_of_natDegree_eq_zero
    (Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hd (C_ne_zero.mpr hg)).trans_eq (natDegree_C _)))
  rw [map_sub, ← eval_map_apply, ← eval_map_apply, he, eval_C, eval_C, sub_self]

theorem compare_factor (π : R →+* L) {f g : R} (hf : Prime f)
    (hk : ∀ a : R, f ∣ a ↔ π a = 0)
    {A G : R[X]} {N M : ℕ} (h : A ∣ C f ^ M * G)
    (hA : eval 0 A = f^N * g) (hG : G.map π = C (π g)) (hg : π g ≠ 0) :
    f^(N+1) ∣ eval 1 A - eval 0 A := by
  have hp : Prime (C f : R[X]) := prime_C_iff.mpr hf
  have hG₀ : π (eval 0 G) ≠ 0 := by rw [← eval_map_apply, hG, eval_C]; exact hg
  induction N generalizing A M with
  | zero =>
    rw [pow_zero, one_mul] at hA
    have hh : ¬C f ∣ A := by
      intro hh
      have hd : f ∣ eval 0 A := by simpa using map_dvd (evalRingHom 0) hh
      exact hg ((hk _).mp (hA ▸ hd))
    have hc := (hp.irreducible.isRelPrime_iff_not_dvd.mpr hh).symm
    rw [zero_add, pow_one, hk]
    exact factor_constant_residue π hG hg (hc.pow_right.dvd_of_dvd_mul_left h)
  | succ N ih =>
    have hne : ¬ A ∣ G := by
      intro hd
      have hh : f ∣ eval 0 A := by rw [hA, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact hG₀ ((hk _).mp (hh.trans (map_dvd (evalRingHom 0) hd)))
    cases M with
    | zero => exact (hne (by simpa using h)).elim
    | succ M =>
      have hd : C f ∣ A := by
        by_contra hh
        have hc := (hp.irreducible.isRelPrime_iff_not_dvd.mpr hh).symm
        exact hne (hc.pow_right.dvd_of_dvd_mul_left h)
      obtain ⟨B, rfl⟩ := hd
      rw [pow_succ', mul_assoc, mul_dvd_mul_iff_left hp.ne_zero] at h
      rw [eval_mul, eval_C, pow_succ', mul_assoc, mul_right_inj' hf.ne_zero] at hA
      rw [eval_mul, eval_mul, eval_C, eval_C, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (ih h hA)

end KorasRussell.Relative.Homogeneous
