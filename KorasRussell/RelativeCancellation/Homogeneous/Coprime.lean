module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Squarefree.Basic
public import KorasRussell.RelativeCancellation.Homogeneous.Coordinates

/-! Coprimality of the marked coordinates and the generic slice. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {B : Type*} [CommRing B] [DecompositionMonoid B]

theorem marks_relPrime {x y u s v : B} {m r : ℕ} (hm : 0 < m)
    (hu : IsRelPrime u x) (hs : s = x^r + u*y)
    (hv : x*v = s^m + u*u^m) : IsRelPrime u s ∧ IsRelPrime u v ∧ IsRelPrime s v := by
  have h : IsRelPrime u s := hs.symm ▸ (hu.pow_right.add_mul_left_right y)
  have he : IsRelPrime u (x*v) := by
    rw [hv]
    exact h.pow_right.add_mul_left_right _
  have h' : IsRelPrime s v := by
    intro d hd hd'
    have hh := dvd_mul_of_dvd_right hd' x
    rw [hv] at hh
    have h₀ := (dvd_add_right (dvd_pow hd hm.ne')).mp hh
    rw [← pow_succ'] at h₀
    exact h.symm.pow_right hd h₀
  exact ⟨h, he.of_mul_right_right, h'⟩

variable (k : Type*) [Field k] (n m r : ℕ)

theorem x_relPrime (k : Type*) [Field k] (m : ℕ) :
    IsRelPrime (Model.u k m) (X 0 : Model.Three k) := by
  apply IsRelPrime.symm
  apply MvPolynomial.prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  have he := map_dvd (aeval (![0,1,0] : Fin 3 → k)) h
  simp [Model.u, Model.first] at he

theorem U_relPrime_x : IsRelPrime (U k n m) (x k n) := by
  apply IsRelPrime.symm
  have hp : Prime (x k n) := (MvPolynomial.prime_C_iff _).mpr MvPolynomial.prime_X
  apply hp.irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  have he := map_dvd (point (k := k) 0 1 0 (0 : Fin n → k)) h
  simp [point_U, Model.first] at he

theorem U_ne_zero : U k n m ≠ 0 := by
  intro h
  have he := congrArg (point (k := k) 0 1 0 (0 : Fin n → k)) h
  simp [point_U, Model.first] at he

theorem V_ne_zero (hm : 0 < m) (hr : 0 < r) : V k n m r ≠ 0 := by
  intro h
  have he := congrArg (point (k := k) 1 0 0 (0 : Fin n → k)) (relation k n m r hr)
  rw [h] at he
  simp [point_U, point_S, Model.first, mid, zero_pow hm.ne'] at he

theorem speed_ne_zero (hm : 0 < m) (hr : 0 < r) : speed k n m r ≠ 0 :=
  mul_ne_zero (U_ne_zero _ _ _) (V_ne_zero _ _ _ _ hm hr)

theorem U_relPrime_V (hm : 0 < m) (hr : 0 < r) : IsRelPrime (U k n m) (V k n m r) :=
  (marks_relPrime hm (U_relPrime_x k n m) (y := y k n) (r := r) rfl
    (relation k n m r hr)).2.1

theorem S_relPrime_V (hm : 0 < m) (hr : 0 < r) : IsRelPrime (S k n m r) (V k n m r) :=
  (marks_relPrime hm (U_relPrime_x k n m) (y := y k n) (r := r) rfl
    (relation k n m r hr)).2.2

end KorasRussell.Relative.Homogeneous
