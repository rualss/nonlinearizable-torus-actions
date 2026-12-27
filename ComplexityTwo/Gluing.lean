module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
Parts of §§10–12. The maps are actual ring maps of quotients and localizations.
Left regularity suffices. In particular no reducedness of the special fibre is assumed.
-/
@[expose] public section

namespace ComplexityTwo.Gluing
open Ideal

variable {A B : Type*} [CommRing A] [CommRing B]
variable (f : A →+* B) (x : A)

/-- Induced map on the quotient by the n-th power of the chosen element. -/
def modPow (n : ℕ) : A ⧸ span {x ^ n} →+* B ⧸ span {f x ^ n} :=
  Ideal.quotientMap _ f (by
    intro a ha
    rw [Ideal.mem_span_singleton] at ha
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← map_pow]
    exact map_dvd f ha)

theorem modPow_inj_iff (n : ℕ) :
    Function.Injective (modPow f x n) ↔ ∀ a, f x ^ n ∣ f a → x ^ n ∣ a := by
  rw [injective_iff_map_eq_zero]
  constructor
  · intro h a ha
    specialize h (Ideal.Quotient.mk _ a)
    simpa only [modPow, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] using h (by
        simpa only [modPow, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] using ha)
  · intro h b hb
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [modPow, Ideal.quotientMap_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hb
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h a hb))

theorem modPow_surj_iff (n : ℕ) :
    Function.Surjective (modPow f x n) ↔ ∀ b, ∃ a, f x ^ n ∣ b - f a := by
  constructor
  · intro h b
    obtain ⟨u, hu⟩ := h (Ideal.Quotient.mk _ b)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨a, ?_⟩
    rw [modPow, Ideal.quotientMap_mk] at hu
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hu.symm)
  · intro h b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, ha⟩ := h b
    exact ⟨Ideal.Quotient.mk _ a, (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ha)).symm⟩

/-- All infinitesimal thickenings. The two inductions use different hypotheses. -/
theorem lift_special_inj (hy : IsLeftRegular (f x)) (h : Function.Injective (modPow f x 1))
    (n : ℕ) : Function.Injective (modPow f x n) := by
  rw [modPow_inj_iff] at h ⊢
  simp only [pow_one] at h
  induction n with
  | zero => simp
  | succ n ih =>
    intro a ha
    rw [pow_succ'] at ha ⊢
    obtain ⟨b, rfl⟩ := h a (dvd_trans (dvd_mul_right _ _) ha)
    obtain ⟨u, hu⟩ := ha
    rw [map_mul, mul_assoc] at hu
    exact mul_dvd_mul_left x (ih b ⟨u, hy hu⟩)

theorem lift_special_surj (h : Function.Surjective (modPow f x 1))
    (n : ℕ) : Function.Surjective (modPow f x n) := by
  rw [modPow_surj_iff] at h ⊢
  simp only [pow_one] at h
  induction n with
  | zero => intro b; exact ⟨0, by simp⟩
  | succ n ih =>
    intro b
    obtain ⟨a, d, hd⟩ := h b
    obtain ⟨a', d', hd'⟩ := ih d
    refine ⟨a + x * a', d', ?_⟩
    rw [map_add, map_mul, ← sub_sub, hd, ← mul_sub, hd', pow_succ', mul_assoc]

theorem lift_special (hy : IsLeftRegular (f x)) (h : Function.Bijective (modPow f x 1))
    (n : ℕ) : Function.Bijective (modPow f x n) :=
  ⟨lift_special_inj f x hy h.1 n, lift_special_surj f x h.2 n⟩

/-- Remove any finite power of x from a representation of b. -/
theorem saturation (hy : IsLeftRegular (f x)) (h : Function.Injective (modPow f x 1))
    {n : ℕ} {a : A} {b : B} (hab : f a = f x ^ n * b) : ∃ c, f c = b := by
  have hn := (modPow_inj_iff f x n).mp (lift_special_inj f x hy h n)
  obtain ⟨c, rfl⟩ := hn a ⟨b, hab⟩
  rw [map_mul, map_pow] at hab
  exact ⟨c, hy.pow n hab⟩

/-- The final gluing step. Only *injectivity* on the closed fibre is used. -/
theorem global_bijective (hx : IsLeftRegular x) (hy : IsLeftRegular (f x))
    (h : Function.Injective (modPow f x 1))
    (hloc : Function.Bijective (IsLocalization.Away.map
        (Localization.Away x) (Localization.Away (f x)) f x)) :
    Function.Bijective f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨n, hn⟩ := (IsLocalization.Away.map_injective_iff _ f x).mp hloc.1 a ha
    exact (hx.pow n).mul_left_eq_zero_iff.mp hn
  · intro b
    obtain ⟨a, n, hab⟩ := (IsLocalization.Away.map_surjective_iff _ _ f x).mp hloc.2 b
    exact saturation f x hy h hab

/-- Clearing an arbitrary integral order, i.e. x^(n-m), without fractions in A. -/
theorem intersection (hy : IsLeftRegular (f x)) (h : Function.Injective (modPow f x 1))
    (z : Localization.Away x) (m n : ℕ) :
    let i := algebraMap A (Localization.Away x)
    let j := algebraMap B (Localization.Away (f x))
    let g := IsLocalization.Away.map (Localization.Away x) (Localization.Away (f x)) f x
    (∃ b, g (z * i x ^ m) = j (f x ^ n * b)) ↔
      (∃ a, z * i x ^ m = i (x ^ n * a)) := by
  intro i j g
  have hg (a : A) : g (i a) = j (f a) := IsLocalization.map_eq _ _
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj x (z * i x ^ m)
    have hj : Function.Injective j := by
      intro c d hcd
      obtain ⟨⟨_, k', rfl⟩, heq⟩ :=
        (IsLocalization.eq_iff_exists (Submonoid.powers (f x)) _).mp hcd
      exact hy.pow k' heq
    have hab : f a = (f x) ^ (n + k) * b := by
      apply hj
      rw [← hg, ← ha, map_mul, hb, map_pow, hg, pow_add, ← map_pow j, ← map_mul j]
      congr 1; ac_rfl
    obtain ⟨c, hc⟩ := (modPow_inj_iff f x (n + k)).mp
      (lift_special_inj f x hy h (n + k)) a ⟨b, hab⟩
    refine ⟨c, ((IsLocalization.Away.algebraMap_isUnit x
      (S := Localization.Away x)).pow k).mul_right_cancel ?_⟩
    rw [ha, hc, pow_add]
    simp only [map_mul, map_pow, i]
    rw [mul_right_comm]
  · rintro ⟨a, ha⟩
    exact ⟨f a, by rw [ha, hg, map_mul, map_pow]⟩

abbrev Hat := AdicCompletion (Ideal.span {x}) A

/-- Compatible evaluation of a completed element at two orders. -/
theorem compatible_eval (I : Ideal A) {m n : ℕ} (hmn : m ≤ n) (a : AdicCompletion I A) :
    Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n a) =
      AdicCompletion.evalₐ I m a := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I A a
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hmn c

/-- Regularity of x survives principal completion with no finiteness
or separation hypotheses. Work one level higher and cancel x in A. -/
theorem completion_regular (hx : IsLeftRegular x) :
    IsLeftRegular (algebraMap A (Hat x) x) := by
  let I := Ideal.span {x}
  let α := algebraMap A (Hat x)
  change Function.Injective (LinearMap.mulLeft (Hat x) (α x))
  rw [injective_iff_map_eq_zero]
  intro a ha
  change α x * a = 0 at ha
  apply AdicCompletion.ext_evalₐ
  intro n
  let f := AdicCompletion.evalₐ I (n+1)
  let π := Ideal.Quotient.mk (I^(n+1))
  obtain ⟨b,hb⟩ := Ideal.Quotient.mk_surjective (f a)
  have he : π (x*b)=0 := by
    have hh : f (α x) = π x := AdicCompletion.evalₐ_of I (n+1) x
    rw [map_mul,← hh,hb,← map_mul,ha,map_zero]
  have hd : x^n ∣ b := by
    rw [Ideal.Quotient.eq_zero_iff_mem] at he
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton,pow_succ'] at he
    obtain ⟨c,hc⟩ := he
    rw [mul_assoc] at hc
    exact ⟨c,hx hc⟩
  rw [map_zero,← compatible_eval I (Nat.le_succ n) a,← hb]
  change Ideal.Quotient.mk (I^n) b = 0
  rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow,Ideal.mem_span_singleton]
  exact hd

/-- An elementary way to reflect divisibility from the completion, at all orders. -/
theorem completion_reflects (n : ℕ) :
    Function.Injective (modPow (algebraMap A (Hat x)) x n) := by
  rw [modPow_inj_iff]
  rintro a ⟨b, hab⟩
  let I := Ideal.span {x}
  let π := AdicCompletion.evalₐ I n
  let α := algebraMap A (Hat x)
  have he (r : A) : π (α r) = Ideal.Quotient.mk (I ^ n) r :=
    AdicCompletion.evalₐ_of I n r
  have hz : π (α (x ^ n)) = 0 := by
    rw [he, Ideal.Quotient.eq_zero_iff_mem]
    simp [I, Ideal.span_singleton_pow]
  have haz : π (α a) = 0 := by
    rw [show α a = (α x)^n * b from hab, ← map_pow, map_mul, hz, zero_mul]
  rw [he, Ideal.Quotient.eq_zero_iff_mem] at haz
  simpa only [I, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using haz

/-- The intersection formula of §10, for all positive, zero and negative orders. -/
theorem completion_intersection (hx : IsLeftRegular x)
    (z : Localization.Away x) (m n : ℕ) :
    let f := algebraMap A (Hat x)
    let i := algebraMap A (Localization.Away x)
    let j := algebraMap (Hat x) (Localization.Away (f x))
    let g := IsLocalization.Away.map (Localization.Away x) (Localization.Away (f x)) f x
    (∃ b, g (z * i x ^ m) = j (f x ^ n * b)) ↔
      (∃ a, z * i x ^ m = i (x ^ n * a)) :=
  intersection _ x (completion_regular x hx) (completion_reflects x 1) z m n

/-- Componentwise ring isomorphisms commuting with reduction yield a ring
isomorphism of the two adic completions even for different base rings. -/
theorem lift_system (I : Ideal A) (J : Ideal B)
    (e : ∀ n : ℕ, (A ⧸ I ^ n) ≃+* (B ⧸ J ^ n))
    (h : ∀ {m n : ℕ} (hmn : m ≤ n) u,
      Ideal.Quotient.factorPow J hmn (e n u) = e m (Ideal.Quotient.factorPow I hmn u)) :
    ∃ E : AdicCompletion I A ≃+* AdicCompletion J B,
      ∀ a n, AdicCompletion.evalₐ J n (E a) = e n (AdicCompletion.evalₐ I n a) := by
  let F (n : ℕ) := (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom
  let G (n : ℕ) := (e n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (F n) = F m := by
    intro m n hle
    apply RingHom.ext
    intro a
    change Ideal.Quotient.factorPow J hle (e n (AdicCompletion.evalₐ I n a)) =
      e m (AdicCompletion.evalₐ I m a)
    rw [h, compatible_eval]
  have hg : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow I hle).comp (G n) = G m := by
    intro m n hle
    apply RingHom.ext
    intro b
    change Ideal.Quotient.factorPow I hle ((e n).symm (AdicCompletion.evalₐ J n b)) =
      (e m).symm (AdicCompletion.evalₐ J m b)
    apply (e m).injective
    rw [← h, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, compatible_eval]
  let p := AdicCompletion.liftRingHom J F hf
  let q := AdicCompletion.liftRingHom I G hg
  have hp (a n) : AdicCompletion.evalₐ J n (p a) = e n (AdicCompletion.evalₐ I n a) :=
    AdicCompletion.evalₐ_liftRingHom _ _ _ n a
  have hq (b n) : AdicCompletion.evalₐ I n (q b) = (e n).symm (AdicCompletion.evalₐ J n b) :=
    AdicCompletion.evalₐ_liftRingHom _ _ _ n b
  have hi : Function.LeftInverse q p := by
    intro a
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [hq, hp, RingEquiv.symm_apply_apply]
  have hs : Function.RightInverse q p := by
    intro b
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [hp, hq, RingEquiv.apply_symm_apply]
  exact ⟨RingEquiv.ofBijective p ⟨hi.injective, hs.surjective⟩, hp⟩

/-- The extension of the given ring map in §11. -/
theorem completion_equiv (hy : IsLeftRegular (f x)) (h : Function.Bijective (modPow f x 1)) :
    ∃ E : Hat x ≃+* Hat (f x), ∀ a, E (algebraMap A (Hat x) a) =
      algebraMap B (Hat (f x)) (f a) := by
  let I := Ideal.span {x}
  let J := Ideal.span {f x}
  have hw (n : ℕ) : ∃ e : (A ⧸ I ^ n) ≃+* (B ⧸ J ^ n), ∀ a,
      e (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := by
    dsimp [I, J]
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_pow]
    exact ⟨RingEquiv.ofBijective _ (lift_special f x hy h n), fun _ => rfl⟩
  choose e he using hw
  obtain ⟨E, hE⟩ := lift_system I J e (by
    intro m n hmn u
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [he]
    exact (he m a).symm)
  refine ⟨E, fun a => ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  change AdicCompletion.evalₐ J n (E (AdicCompletion.of I A a)) =
    AdicCompletion.evalₐ J n (AdicCompletion.of J B (f a))
  rw [hE, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, he]

/-- Every completed element can be approximated by a genuine ring element
to arbitrary order. The error is a multiple of x^n in the completion. -/
theorem completion_density (n : ℕ) (u : Hat x) :
    ∃ a : A, algebraMap A (Hat x) x ^ n ∣ u - algebraMap A (Hat x) a := by
  let I := Ideal.span {x}
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n u)
  refine ⟨a, ?_⟩
  have hv : u - algebraMap A (Hat x) a ∈
      (AdicCompletion.eval I A n).ker := by
    rw [LinearMap.mem_ker, ← AdicCompletion.factor_evalₐ_eq_eval I _
      (show I ^ n ≤ I ^ n • ⊤ by simp)]
    change Ideal.Quotient.factor _ (AdicCompletion.evalₐ I n
       (u - AdicCompletion.of I A a)) = 0
    rw [map_sub, AdicCompletion.evalₐ_of, ha, sub_self, map_zero]
  have hfg : I.FG := Submodule.fg_span_singleton x
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hfg] at hv
  simpa only [I, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    Algebra.smul_def, map_pow, dvd_def, eq_comm] using hv

end ComplexityTwo.Gluing
