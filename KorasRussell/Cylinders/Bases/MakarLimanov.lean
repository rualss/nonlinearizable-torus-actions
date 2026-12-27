module

public import KorasRussell.Cylinders.Bases.Boundary
public import KorasRussell.CyclicCovers.Intrinsic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Makar–Limanov invariant

Each automorphism preserves the marked prime ideal. Restricting the
polynomial flow to its quotient shows that every locally nilpotent
derivation kills the marked element. For the reverse inclusion we
evaluate two triangular flows at suitable times in the fraction field.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell

namespace LND

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

/-- A prime element whose principal ideal is stable under every time map
belongs to the kernel of the derivation. -/
theorem fixed_prime [IsDomain B] {D : Derivation k B B} (hD : LocallyNilpotent D)
    {x : B} (hx : Prime x) (h : ∀ t, x ∣ hD.timeEquiv t x) : D x = 0 := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  let I := Ideal.span {x}
  let π := Ideal.Quotient.mk I
  have : IsDomain (B ⧸ I) :=
    (Ideal.Quotient.isDomain_iff_prime I).mpr ((Ideal.span_singleton_prime hx.ne_zero).mpr hx)
  let i := π.comp (algebraMap k B)
  have he : (hD.flow x).map π = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective i.injective).mono
    rintro _ ⟨t, rfl⟩
    change IsRoot _ (π (algebraMap k B t))
    rw [IsRoot.def, eval_map, eval₂_at_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h t))
  apply noLogDerivative D hD
  have h₁ := congrArg (fun P : Polynomial (B ⧸ I) => P.coeff 1) he
  rw [coeff_map, coeff_zero] at h₁
  have hd : (hD.flow x).coeff 1 = D x := by simpa using hD.flow_coeff x 1
  rw [hd] at h₁
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h₁)

variable {L : Type*} [CommRing L] [Algebra k L] {D : Derivation k B B}

def LocallyNilpotent.evaluate (hD : LocallyNilpotent D) (f : B →ₐ[k] L) (s : L) : B →ₐ[k] L :=
  (aevalTower f s).comp hD.flow

theorem LocallyNilpotent.evaluate_fixed (hD : LocallyNilpotent D) (f : B →ₐ[k] L) (s : L)
    {a : B} (ha : D a = 0) : hD.evaluate f s a = f a := by
  rw [evaluate, AlgHom.comp_apply, hD.flow_constant ha, aevalTower_C]

theorem LocallyNilpotent.evaluate_linear (hD : LocallyNilpotent D) (f : B →ₐ[k] L) (s : L)
    {a : B} (ha : D (D a) = 0) : hD.evaluate f s a = f a + f (D a) * s := by
  have h : hD.flow a = C a + C (D a) * X := by
    apply derivative_ext k
    · simp [hD.eval_zero_flow]
    · simp [hD.derivative_flow, hD.flow_constant ha]
  rw [evaluate, AlgHom.comp_apply, h, map_add, map_mul, aevalTower_X, aevalTower_C, aevalTower_C]

end LND

open LND

namespace Bases

open PolynomialCover

variable {k : Type*} [Field k] {p q d : ℕ}

theorem domain_kr (k : Type*) [Field k] (p q d : ℕ) (hp : 0 < p) :
    IsDomain (KR k p q d) := by
  have := domain q d hp (X_ne_zero (R := k))
  exact Function.Injective.isDomain _ (specialization k p q d).injective

theorem axis_prime (k : Type*) [Field k] (p q d : ℕ)
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) :
    Prime (KR.x k p q d) := by
  rw [← MulEquiv.prime_iff (specialization k p q d), specialization_x]
  simpa only [map_zero, sub_zero, Coordinate.param] using fibre_prime (0 : k) hp hc hd (X_ne_zero (R := k))

variable [CharZero k]

/-- The boundary computation forces every locally nilpotent derivation
to annihilate the marked coordinate. -/
theorem fixed_axis (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {D : Derivation k (KR k p q d) (KR k p q d)} (hD : LocallyNilpotent D) :
    D (KR.x k p q d) = 0 := by
  have := domain_kr k p q d (by omega)
  apply fixed_prime hD (axis_prime k p q d (by omega) hc (by omega))
  intro t
  obtain ⟨f, hf, he⟩ := image_inBase hp hq hc hd (hD.timeEquiv t) (InBase.of_rep NoY.x)
  change KR.proj k p q d f = hD.timeEquiv t (KR.x k p q d) at he
  rw [← he]
  exact map_dvd (KR.proj k p q d) (image_axis_dvd hp hq hc hd hd (hD.timeEquiv t) hf he)

section Translation

variable {B : Type*} [CommRing B] [IsDomain B] [Algebra k B]

/-- Evaluate two flows at rational times to set both moving coordinates
equal to zero. The resulting equality for an invariant descends through
the inclusion into the fraction field. -/
theorem eliminate_pair {x z t a : B} (hx : x ≠ 0) (m : ℕ)
    (ha : a ∈ Algebra.adjoin k {x, z, t})
    {D E : Derivation k B B} (hD : LocallyNilpotent D) (hE : LocallyNilpotent E)
    (hDx : D x = 0) (hDz : D z = x^m) (hDt : D t = 0) (hDa : D a = 0)
    (hEx : E x = 0) (hEz : E z = 0) (hEt : E t = x^m) (hEa : E a = 0) :
    a ∈ Algebra.adjoin k ({x} : Set B) := by
  let L := FractionRing B
  let ι := IsScalarTower.toAlgHom k B L
  have hι : Function.Injective ι := IsFractionRing.injective B L
  have hne : ι (x^m) ≠ 0 := (map_ne_zero_iff ι hι).mpr (pow_ne_zero _ hx)
  let f := hD.evaluate ι (-ι z / ι (x^m))
  have fx : f x = ι x := hD.evaluate_fixed _ _ hDx
  have fz : f z = 0 := by
    have hz : D (D z) = 0 := by rw [hDz, D.leibniz_pow, hDx, smul_zero, smul_zero]
    rw [show f = _ from rfl, hD.evaluate_linear _ _ hz, hDz, mul_div_cancel₀ _ hne,
      add_neg_cancel]
  have fa : f a = ι a := hD.evaluate_fixed _ _ hDa
  let g := hE.evaluate f (-f t / f (x^m))
  have gx : g x = ι x := (hE.evaluate_fixed _ _ hEx).trans fx
  have gz : g z = 0 := (hE.evaluate_fixed _ _ hEz).trans fz
  have gt : g t = 0 := by
    have ht : E (E t) = 0 := by rw [hEt, E.leibniz_pow, hEx, smul_zero, smul_zero]
    have hn : f (x^m) ≠ 0 := by rwa [map_pow, fx, ← map_pow]
    unfold g
    rw [hE.evaluate_linear _ _ ht, hEt, mul_div_cancel₀ _ hn, add_neg_cancel]
  have ga : g a = ι a := (hE.evaluate_fixed _ _ hEa).trans fa
  let S := Algebra.adjoin k ({x} : Set B)
  have he (b : B) (hb : b ∈ Algebra.adjoin k {x, z, t}) :
      ∃ c ∈ S, g b = ι c := by
    induction hb using Algebra.adjoin_induction with
    | mem b h =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨_, Algebra.subset_adjoin (Set.mem_singleton _), gx⟩
      · exact ⟨0, S.zero_mem, gz.trans (map_zero ι).symm⟩
      · exact ⟨0, S.zero_mem, gt.trans (map_zero ι).symm⟩
    | algebraMap r => exact ⟨_, S.algebraMap_mem r, (g.commutes r).trans (ι.commutes r).symm⟩
    | add b c _ _ ib ic =>
      obtain ⟨u, hu, hb⟩ := ib
      obtain ⟨v, hv, hc⟩ := ic
      exact ⟨_, S.add_mem hu hv, by rw [map_add, hb, hc, map_add]⟩
    | mul b c _ _ ib ic =>
      obtain ⟨u, hu, hb⟩ := ib
      obtain ⟨v, hv, hc⟩ := ic
      exact ⟨_, S.mul_mem hu hv, by rw [map_mul, hb, hc, map_mul]⟩
  obtain ⟨c, hc, heq⟩ := he a ha
  exact (hι (ga.symm.trans heq)).symm ▸ hc

end Translation
end Bases

/-- The Makar–Limanov invariant is exactly the algebra of the marked line. -/
theorem makarLimanov (k : Type*) [Field k] [CharZero k] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) :
    {a : KR k p q d | ∀ D : Derivation k (KR k p q d) (KR k p q d),
        LocallyNilpotent D → D a = 0} =
      (Algebra.adjoin k ({KR.x k p q d} : Set (KR k p q d)) : Set (KR k p q d)) := by
  have := Bases.domain_kr k p q d (by omega)
  ext a
  constructor
  · intro h
    let π := KR.proj k p q d
    have surj : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
    have ker (f : Bases.Ambient k) : π f = 0 ↔ equation k p q d ∣ f := Bases.proj_zero
    obtain ⟨D, hD, dx, dz, dt⟩ := Bases.triangular 1 0 surj ker
    obtain ⟨E, hE, ex, ez, et⟩ := Bases.triangular 0 1 surj ker
    simp only [Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, map_pow] at dz dt ez et
    have hne : KR.x k p q d ≠ 0 :=
      (Bases.axis_prime k p q d (by omega) hc (by omega)).ne_zero
    have hd0 : D ≠ 0 := by
      intro hzero
      apply pow_ne_zero d hne
      rw [← show D (KR.z k p q d) = KR.x k p q d ^ d from dz, hzero]
      rfl
    have ha := (Bases.invariant_of_nonzero hp hq hc hd hd0 hD (h D hD)).mem_adjoin
    exact Bases.eliminate_pair hne d ha hD hE dx dz dt (h D hD) ex ez et (h E hE)
  · intro ha D hD
    have hle : Algebra.adjoin k ({KR.x k p q d} : Set _) ≤ constants D :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Bases.fixed_axis hp hq hc hd hD))
    exact hle ha

end KorasRussell
