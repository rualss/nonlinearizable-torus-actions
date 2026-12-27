module

public import KorasRussell.Cylinders.Bases.Boundary
public import Mathlib.Tactic.LinearCombination

/-!
# Recovering the modification exponent

Put J = x + z^p + t^q. If a polynomial b in x, z, t is divisible by x
in the hypersurface algebra, then b belongs to (x,J). Divisibility by
x^(d+1) forces b into (x,J²), by differentiating a lifting identity in y.
Together with the intrinsic base subalgebra and the boundary divisor, this
distinguishes all modification exponents.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Bases

variable {k : Type*} [Field k] {p q d e : ℕ}

private theorem agree_base {A : Type*} [CommRing A] [Algebra k A]
    {φ ψ : Ambient k →ₐ[k] A} (hx : φ (X 0) = ψ (X 0))
    (hz : φ (X 2) = ψ (X 2)) (ht : φ (X 3) = ψ (X 3)) {f : Ambient k} (hf : NoY f) :
    φ f = ψ f := by
  rw [f.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [monomial_four, hf.exponent hi, pow_zero, mul_one]
  simp only [map_mul, map_pow, hx, hz, ht, C_eq_algebraMap, AlgHom.commutes]

/-- Lift the restriction to the base by sending y to zero. -/
theorem lift_base [CharZero k] (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (he : 2 ≤ e) (φ : KR k p q d ≃ₐ[k] KR k p q e) :
    ∃ F : Ambient k →ₐ[k] Ambient k, (∀ f, NoY (F f)) ∧
      (∀ f, NoY f → KR.proj k p q e (F f) = φ (KR.proj k p q d f)) ∧ X 0 ∣ F (X 0) := by
  obtain ⟨x, hx, hx'⟩ := image_inBase hp hq hc he φ (InBase.of_rep NoY.x)
  obtain ⟨z, hz, hz'⟩ := image_inBase hp hq hc he φ (InBase.of_rep NoY.z)
  obtain ⟨t, ht, ht'⟩ := image_inBase hp hq hc he φ (InBase.of_rep NoY.t)
  let v : Fin 4 → Ambient k := ![x, 0, z, t]
  let F : Ambient k →ₐ[k] Ambient k := aeval v
  have h (i : Fin 4) : NoY (F (X i)) := by
    rw [show F (X i) = v i from aeval_X v i]
    fin_cases i
    · exact hx
    · exact NoY.zero
    · exact hz
    · exact ht
  refine ⟨F, fun f => ?_, fun f hf => ?_, ?_⟩
  · induction f using MvPolynomial.induction_on with
    | C c => rw [show F (C c) = C c from aeval_C _ _]; exact NoY.scalar c
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f i hf => rw [map_mul]; exact hf.mul (h i)
  · apply agree_base (φ := (KR.proj k p q e).comp F) (ψ := φ.toAlgHom.comp (KR.proj k p q d))
      _ _ _ hf
    · rw [AlgHom.comp_apply, show F (X 0) = x from aeval_X v 0]
      exact hx'
    · rw [AlgHom.comp_apply, show F (X 2) = z from aeval_X v 2]
      exact hz'
    · rw [AlgHom.comp_apply, show F (X 3) = t from aeval_X v 3]
      exact ht'
  · rw [show F (X 0) = x from aeval_X v 0]
    exact image_axis_dvd hp hq hc hd he φ hx hx'

theorem lifted_divisibility {r : ℕ} {f : Ambient k}
    (h : KR.x k p q d ^ r ∣ KR.proj k p q d f) :
    ∃ U V : Ambient k, f - X 0 ^ r * U = equation k p q d * V := by
  obtain ⟨u, hu⟩ := h
  have hπ : Function.Surjective (KR.proj k p q d) := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨U, rfl⟩ := hπ u
  refine ⟨U, ?_⟩
  change equation k p q d ∣ f - X 0 ^ r * U
  rw [← proj_zero, map_sub, map_mul, map_pow, hu, KR.x, sub_self]

private theorem boundary_difference (hd : 0 < d) :
    X 0 ∣ equation k p q d - center k p q := by
  rw [equation_center, add_sub_cancel_right]
  exact dvd_mul_of_dvd_left (dvd_pow_self _ hd.ne') _

/-- The order-one constraint modulo x. -/
theorem first_order (hd : 0 < d) {f : Ambient k}
    (h : KR.x k p q d ∣ KR.proj k p q d f) :
    ∃ V : Ambient k, X 0 ∣ f - center k p q * V := by
  obtain ⟨U,V,hV⟩ := lifted_divisibility (r := 1) (by rwa [pow_one] : KR.x k p q d ^ 1 ∣ _)
  obtain ⟨a, ha⟩ := boundary_difference (k := k) (p := p) (q := q) hd
  refine ⟨V, U + a * V, ?_⟩
  rw [pow_one] at hV
  linear_combination hV + V * ha

/-- The stronger constraint after passing the modification exponent. -/
theorem beyond_exponent (hq : 0 < q) (hd : 0 < d) {f : Ambient k} (hf : NoY f)
    (h : KR.x k p q d ^ (d+1) ∣ KR.proj k p q d f) :
    ∃ W : Ambient k, X 0 ∣ f - center k p q ^ 2 * W := by
  let F := equation k p q d
  let J := center k p q
  let x : Ambient k := X 0
  have hx : x ∣ F - J := boundary_difference hd
  have hc : IsRelPrime (x^d) F := by
    apply IsRelPrime.pow_left
    apply prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    intro hF
    exact center_not_dvd hq (show x ∣ J by simpa only [sub_sub_cancel] using dvd_sub hF hx)
  obtain ⟨U,V,hV⟩ := lifted_divisibility h
  change f - x ^ (d+1) * U = F * V at hV
  have hp : pderiv 1 F = x^d := by
    dsimp only [F]
    rw [equation_center, y_linear_derivative _ center_noY]
  have hder := congrArg (pderiv 1) hV
  rw [map_sub, hf.derivative, Derivation.leibniz, Derivation.leibniz,
    show pderiv 1 (x^(d+1)) = 0 from (NoY.x.pow _).derivative, hp,
    smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ] at hder
  have hdvd : x^d ∣ pderiv 1 V := by
    apply hc.dvd_of_dvd_mul_left
    refine ⟨-x * pderiv 1 U - V, ?_⟩
    linear_combination -hder
  obtain ⟨w, hw⟩ := hdvd
  rw [hw] at hder
  have hv : V = -x * pderiv 1 U - F*w := by
    apply mul_left_cancel₀ (pow_ne_zero d (show x ≠ 0 from X_ne_zero _))
    linear_combination -hder
  obtain ⟨a, ha⟩ := hx
  refine ⟨-w, x^d * U - F * pderiv 1 U - a * (F+J) * w, ?_⟩
  change f - J^2 * (-w) = x * _
  rw [pow_succ] at hV
  linear_combination hV + F * hv - (F+J) * w * ha

end KorasRussell.Bases
