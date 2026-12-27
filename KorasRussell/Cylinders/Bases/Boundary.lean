module

public import KorasRussell.Cylinders.Bases.Derksen

/-!
# Recovering the marked boundary from the base subalgebra

Multiplication by x can return an element outside the base subalgebra to
that subalgebra. An element of the base with this property must be divisible
by x there. This characterizes the principal boundary ideal intrinsically.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Bases

variable (k : Type*) [CommRing k] (p q : ℕ)

/-- The polynomial defining the modification center together with x. -/
def center : Ambient k := X 0 + cusp k p q

variable {k p q} {d e : ℕ}

theorem center_noY : NoY (center k p q) := NoY.x.add cusp_noY

theorem equation_center :
    equation k p q d = X 0 ^ d * X 1 + center k p q := by
  rw [equation_split, coneEquation, add_left_comm, center]

theorem center_rel :
    KR.proj k p q d (center k p q) = -(KR.x k p q d ^ d * KR.y k p q d) := by
  rw [KR.x, KR.y, ← map_pow, ← map_mul, ← map_neg, ← sub_eq_zero, ← map_sub, proj_zero,
    equation_center]
  exact ⟨1, by ring⟩

theorem center_not_dvd [Nontrivial k] (hq : 0 < q) :
    ¬ (X 0 : Ambient k) ∣ center k p q := by
  rintro ⟨f, hf⟩
  have h := congrArg (eval (![0, 0, 1, 0] : Fin 4 → k)) hf
  simp [center, cusp, zero_pow hq.ne'] at h

theorem y_multiple_inBase : InBase (KR.x k p q d ^ d * KR.y k p q d) := by
  refine ⟨0 - center k p q, NoY.zero.sub center_noY, ?_⟩
  rw [map_sub, map_zero, center_rel, zero_sub, neg_neg]

private theorem clear_x (a : KR k p q d) : ∃ n : ℕ, InBase (KR.x k p q d ^ n * a) := by
  have hπ : Function.Surjective (KR.proj k p q d) := Ideal.Quotient.mkₐ_surjective _ _
  have hx (n : ℕ) : InBase (KR.x k p q d ^ n) := ⟨_, NoY.x.pow n, map_pow _ _ _⟩
  obtain ⟨f, rfl⟩ := hπ a
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, (hx _).mul (InBase.of_rep (NoY.scalar _))⟩
  | add f g hf hg =>
    obtain ⟨n, hn⟩ := hf
    obtain ⟨m, hm⟩ := hg
    refine ⟨n+m, ?_⟩
    rw [map_add, mul_add, pow_add]
    apply InBase.add
    · rw [mul_comm (_ ^ n), mul_assoc]
      exact (hx m).mul hn
    · rw [mul_assoc]
      exact (hx n).mul hm
  | mul_X f i hf =>
    obtain ⟨n, hn⟩ := hf
    by_cases hi : i = 1
    · refine ⟨n+d, ?_⟩
      rw [hi, map_mul, pow_add, mul_mul_mul_comm]
      exact hn.mul y_multiple_inBase
    · refine ⟨n, ?_⟩
      rw [map_mul, ← mul_assoc]
      exact hn.mul (InBase.of_rep (degreeOf_X_of_ne (Ne.symm hi)))

variable [IsDomain k]

theorem proj_injective_on_base {f g : Ambient k} (hf : NoY f) (hg : NoY g)
    (h : KR.proj k p q d f = KR.proj k p q d g) : f = g := by
  rw [← sub_eq_zero, ← map_sub, proj_zero] at h
  apply sub_eq_zero.mp
  apply zero_of_dvd_of_degree_lt (i := 1) h
  rw [original_degree_y, show degreeOf 1 (f - g) = 0 from hf.sub hg]
  decide

theorem boundary_witness (hd : 0 < d) (hq : 0 < q) :
    ∃ a : KR k p q d, ¬ InBase a ∧ InBase (KR.x k p q d * a) := by
  let a := KR.x k p q d ^ (d-1) * KR.y k p q d
  have ha : KR.x k p q d * a = KR.x k p q d ^ d * KR.y k p q d := by
    dsimp only [a]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]
  refine ⟨a, ?_, ha.symm ▸ y_multiple_inBase⟩
  rintro ⟨f, hf, he⟩
  have h : KR.proj k p q d (center k p q) = KR.proj k p q d (X 0 * (0 - f)) := by
    rw [center_rel, map_mul, map_sub, map_zero, he, zero_sub, ← ha, KR.x]
    ring
  exact center_not_dvd hq ⟨_, proj_injective_on_base center_noY
    (NoY.x.mul (NoY.zero.sub hf)) h⟩

private theorem boundary_factor (hq : 0 < q) {f : Ambient k} (hf : NoY f)
    {a : KR k p q d} (ha : ¬ InBase a) (hb : InBase (KR.proj k p q d f * a)) :
    X 0 ∣ f := by
  by_contra hn
  obtain ⟨b, hb, he⟩ := hb
  obtain ⟨n, hclear⟩ := clear_x a
  induction n with
  | zero =>
    rw [pow_zero, one_mul] at hclear
    exact ha hclear
  | succ n ih =>
    obtain ⟨g, hg, heg⟩ := hclear
    have H : X 0^(n+1)*b = f*g := by
      apply proj_injective_on_base ((NoY.x.pow _).mul hb) (hf.mul hg) (p := p) (q := q) (d := d)
      rw [map_mul, map_pow, he, map_mul _ f, heg, KR.x]
      ring
    have hdiv : X 0 ∣ f * g := H ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    obtain ⟨u, hu⟩ := (prime_X.dvd_or_dvd hdiv).resolve_left hn
    have hNu : NoY u := by
      rw [hu, mul_comm] at hg
      unfold NoY at hg ⊢
      rwa [degreeOf_mul_X_of_ne _ (by decide : (1 : Fin 4) ≠ 0)] at hg
    apply ih
    refine ⟨u, hNu, ?_⟩
    rw [hu, map_mul, pow_succ', mul_assoc] at heg
    exact (KR.x_regular_of_pos k p q d hq).left heg

theorem image_axis_dvd {K : Type*} [Field K] [CharZero K]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e)
    (φ : KR K p q d ≃ₐ[K] KR K p q e) {f : Ambient K} (hf : NoY f)
    (hf' : KR.proj K p q e f = φ (KR.x K p q d)) : X 0 ∣ f := by
  obtain ⟨a, ha, hb⟩ := boundary_witness (k := K) (p := p)
    (show 0 < d by omega) (show 0 < q by omega)
  apply boundary_factor (show 0 < q by omega) hf (a := φ a)
  · intro h
    apply ha
    simpa only [AlgEquiv.symm_apply_apply] using image_inBase hp hq hc hd φ.symm h
  · rw [hf', ← map_mul]
    exact image_inBase hp hq hc he φ hb

end KorasRussell.Bases
