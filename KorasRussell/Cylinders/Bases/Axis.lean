module

public import KorasRussell.Cylinders.Bases.Exponent
public import KorasRussell.Cylinders.Bases.MakarLimanov
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite

/-!
# The axis is fixed by locally nilpotent derivations

Every algebra isomorphism preserves x up to a nonzero scalar. The
derivation statement follows from the flow on the boundary quotient.
-/

@[expose] public section
noncomputable section

namespace KorasRussell

open MvPolynomial
open Bases

theorem baseEquiv_x (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e)
    (φ : KR k p q d ≃ₐ[k] KR k p q e) :
    ∃ c : k, c ≠ 0 ∧ φ (KR.x k p q d) = algebraMap k _ c * KR.x k p q e := by
  obtain ⟨F, hF, hf, hx⟩ := lift_base hp hq hc hd he φ
  obtain ⟨G, hG, hg, hy⟩ := lift_base hp hq hc he hd φ.symm
  have hFG : F (G (X 0)) = X 0 := by
    apply proj_injective_on_base (p := p) (q := q) (d := e) (hF _) NoY.x
    rw [hf _ (hG _), hg _ NoY.x, AlgEquiv.apply_symm_apply]
  obtain ⟨U, hU⟩ := hx
  obtain ⟨V, hV⟩ := hy
  rw [hV, map_mul, hU, mul_assoc] at hFG
  have hu : IsUnit U :=
    IsUnit.of_mul_eq_one (F V) (mul_left_cancel₀ (X_ne_zero 0)
      (hFG.trans (mul_one _).symm))
  obtain ⟨c, hc, h⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  refine ⟨c, hc.ne_zero, ?_⟩
  rw [KR.x, ← hf _ NoY.x, hU, h, map_mul,
    show KR.proj k p q e (C c) = algebraMap k _ c from (KR.proj k p q e).commutes c,
    mul_comm, KR.x]

namespace Bases

theorem base_domain {k : Type*} [Field k] {p q d : ℕ} (hq : 0 < q) (hd : 0 < d) :
    IsDomain (KR k p q d) := by
  have hne : equation k p q d ≠ 0 :=
    ne_zero_of_degreeOf_ne_zero (show degreeOf 1 (equation k p q d) ≠ 0 by
      rw [original_degree_y]; decide)
  apply (Ideal.Quotient.isDomain_iff_prime (Ideal.span {equation k p q d})).mpr
  rw [Ideal.span_singleton_prime hne, equation_center]
  apply prime_y_linear d center_noY
  intro h
  have hg := dvd_sub h (dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') (X 1))
  rw [add_sub_cancel_left] at hg
  exact center_not_dvd hq hg

end Bases

/-- Every locally nilpotent derivation of the threefold ring fixes x. -/
theorem kr_lnd_x (k : Type*) [Field k] [CharZero k] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (D : Derivation k (KR k p q d) (KR k p q d)) (hn : LND.LocallyNilpotent D) :
    D (KR.x k p q d) = 0 :=
  Bases.fixed_axis hp hq hc hd hn

end KorasRussell
