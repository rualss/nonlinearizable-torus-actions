module

public import KorasRussell.CyclicCovers.Curves.QuadraticNorm

/-!
# Squarefree polynomial representatives of quadratic extensions

For a quadratic subfield of the residue field, the conjugate product gives
a binary norm whose radicand is a nonconstant squarefree polynomial in
the marked function.
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField

namespace KorasRussell.PolynomialCover.Curves

variable {K R : Type*} [Field K] [IsAlgClosed K] [Field R] [Algebra K R] {x : R}

/-- Remove the square part after multiplying numerator and denominator. -/
theorem square_radicand {r : K⟮x⟯} (hr : ¬ IsSquare r) :
    ∃ (s : K⟮x⟯) (P : K[X]), s ≠ 0 ∧ Squarefree P ∧ 0 < P.natDegree ∧
      r = s ^ 2 * aeval (AdjoinSimple.gen K x) P := by
  let τ := AdjoinSimple.gen K x
  have hn : r ≠ 0 := fun h ↦ hr ⟨0,by rw [h,zero_mul]⟩
  obtain ⟨a,b,hb,ha⟩ := rational_fraction r
  obtain ⟨e,P,he,hP⟩ := exists_sq_mul_squarefree (a*b)
  let s := aeval τ e / aeval τ b
  have heq : r = s ^ 2 * aeval τ P := by
    have H := congrArg (aeval τ) he
    rw [map_mul,map_pow,map_mul,← ha] at H
    unfold s
    rw [div_pow,div_mul_eq_mul_div, H, mul_assoc r,
      ← sq, mul_div_cancel_right₀ _ (pow_ne_zero _ hb)]
  have hs : s ≠ 0 := by
    intro h
    exact hn (by rw [heq,h,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul])
  refine ⟨s,P,hs,hP,Nat.pos_of_ne_zero (fun h ↦ hr ?_), heq⟩
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (P.coeff 0) zero_lt_two
  refine ⟨s * algebraMap K K⟮x⟯ c,?_⟩
  rw [← sq,mul_pow,← map_pow,hc,heq,eq_C_of_natDegree_eq_zero h,aeval_C,coeff_C_zero]

variable {ι : Type*} [CharZero K]

/-- A nontrivial quadratic algebraic part forces a scalar radicand and
a principal norm over the marked function field. -/
theorem squarefree_norm {H : MvPolynomial ι K⟮x⟯} (hH : H ≠ 0)
    (χ : MvPolynomial ι K⟮x⟯ →ₐ[K⟮x⟯] R) (hk : ∀ a, χ a = 0 ↔ H ∣ a)
    (hfrac : ∀ z : R, ∃ a b, χ b ≠ 0 ∧ χ b * z = χ a)
    (E : IntermediateField K⟮x⟯ R) [FiniteDimensional K⟮x⟯ E]
    (hd : Module.finrank K⟮x⟯ E = 2) :
    ∃ (P : K[X]) (c : K⟮x⟯) (U V : MvPolynomial ι K⟮x⟯),
      Squarefree P ∧ 0 < P.natDegree ∧ IsSquare (aeval x P) ∧ c ≠ 0 ∧
        U^2 - MvPolynomial.C (aeval (AdjoinSimple.gen K x) P) * V^2 = MvPolynomial.C c * H := by
  let k := K⟮x⟯
  have : CharZero k := (RingHom.charZero_iff (algebraMap K k).injective).mp inferInstance
  have : Algebra.IsQuadraticExtension k E := ⟨hd⟩
  have : IsGalois k E := inferInstance
  obtain ⟨Q,c,hc,hQ⟩ := norm_factor hH χ hk hfrac E.val (AlgHom.id k R) E.val (AlgHom.id k E)
    (fun _ ↦ rfl)
  obtain ⟨η,r,U,V,hη,hr,hUV⟩ := quadratic_norm hd hQ
  obtain ⟨s,P,hs,hP,hp,he⟩ := square_radicand hr
  refine ⟨P,c,U,MvPolynomial.C s * V,hP,hp,?_,hc,?_⟩
  · have hn := (map_eq_zero_iff k.val k.val.injective).not.mpr hs
    have H := congrArg E.val hη
    rw [map_pow,he] at H
    change E.val η ^ 2 = k.val (s^2 * aeval (AdjoinSimple.gen K x) P) at H
    rw [map_mul,map_pow, ← aeval_algHom_apply] at H
    change E.val η ^ 2 = k.val s ^ 2 * aeval x P at H
    refine ⟨E.val η / k.val s,?_⟩
    rw [← sq,div_pow,H,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  · rw [← hUV,he,map_mul,map_pow,mul_pow]
    ring

end KorasRussell.PolynomialCover.Curves
