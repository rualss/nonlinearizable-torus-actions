module

public import KorasRussell.Cylinders.Bases.Exponent

/-!
# Non-isomorphism of the original threefolds

The proof allows an arbitrary algebra isomorphism. Its action on the base
subalgebra and the boundary ideal is forced by the preceding results.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell
namespace Bases

variable {k : Type*} [Field k] {p q d e : ℕ}

private theorem center_square_excluded (hp : 0 < p) (hq : 0 < q)
    {G V W : Ambient k} (h₁ : X 0 ∣ center k p q - G^2*W)
    (h₂ : X 0 ∣ G - center k p q * V) : False := by
  let J := center k p q
  have h : X 0 ∣ J * (1 - J * V^2 * W) := by
    rw [show J * (1 - J * V^2 * W) = J - G^2*W + (G - J*V) * ((G + J*V)*W) by ring]
    exact dvd_add h₁ (dvd_mul_of_dvd_left h₂ _)
  obtain ⟨f, hf⟩ := (prime_X.dvd_or_dvd h).resolve_left (center_not_dvd hq)
  have he := congrArg (eval (fun _ => (0 : k))) hf
  simp [J, center, cusp, zero_pow hp.ne', zero_pow hq.ne'] at he

theorem image_center_dvd (φ : KR k p q d ≃ₐ[k] KR k p q e)
    {F : Ambient k →ₐ[k] Ambient k}
    (hF : ∀ f, NoY f → KR.proj k p q e (F f) = φ (KR.proj k p q d f))
    (hX : X 0 ∣ F (X 0)) :
    KR.x k p q e ^ d ∣ KR.proj k p q e (F (center k p q)) := by
  have hx : KR.x k p q e ∣ φ (KR.x k p q d) := by
    rw [KR.x, KR.x, ← hF _ NoY.x]
    exact map_dvd _ hX
  rw [hF _ center_noY, center_rel, map_neg, map_mul, map_pow]
  exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _)

theorem exponent_le [CharZero k] (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (he : 2 ≤ e) (φ : KR k p q d ≃ₐ[k] KR k p q e) : d ≤ e := by
  by_contra! h
  obtain ⟨F, hF, hf, hx⟩ := lift_base hp hq hc hd he φ
  obtain ⟨G, hG, hg, hy⟩ := lift_base hp hq hc he hd φ.symm
  let J := center k p q
  have hGF : G (F J) = J := by
    apply proj_injective_on_base (p := p) (q := q) (d := d) (hG _) center_noY
    rw [hg _ (hF _), hf _ center_noY, AlgEquiv.symm_apply_apply]
  have h₁ := image_center_dvd φ hf hx
  have h₂ := image_center_dvd φ.symm hg hy
  obtain ⟨W, hW⟩ := beyond_exponent (show 0 < q by omega) (show 0 < e by omega)
    (hF J) ((pow_dvd_pow _ (show e+1 ≤ d from h)).trans h₁)
  obtain ⟨V, hV⟩ := first_order (show 0 < d by omega)
    ((dvd_pow_self _ (show e ≠ 0 by omega)).trans h₂)
  have hdiv := hy.trans (map_dvd G hW)
  rw [map_sub, map_mul, map_pow, hGF] at hdiv
  exact center_square_excluded (show 0 < p by omega) (show 0 < q by omega) hdiv hV

end Bases

/-- Distinct modification exponents give non-isomorphic threefold rings,
even without requiring the isomorphism to preserve x. -/
theorem baseNotIsomorphic (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hne : d ≠ e) :
    ¬ Nonempty (KR k p q d ≃ₐ[k] KR k p q e) := by
  rintro ⟨φ⟩
  exact hne (le_antisymm (Bases.exponent_le hp hq hc hd he φ)
    (Bases.exponent_le hp hq hc he hd φ.symm))

end KorasRussell
