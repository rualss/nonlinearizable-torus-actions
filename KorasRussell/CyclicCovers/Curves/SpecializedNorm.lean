module

public import KorasRussell.CyclicCovers.Curves.SquareRadicand
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Clearing the marked denominators

The generic equation has coefficients rational in x. After returning to the
free variable, all denominators can be cleared by a polynomial in g(w) with
coefficients in the ground field.
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField

namespace KorasRussell.PolynomialCover.Curves

variable {ι K R B S : Type*} [Field K] [Field R] [Algebra K R] {x : R}
  [CommRing B] [Algebra K B] [Field S] [Algebra K S]

theorem rational_embedding {y : S} (hx : Transcendental K x) (hy : Transcendental K y) :
    ∃ ρ : K⟮x⟯ →ₐ[K] S, ρ (AdjoinSimple.gen K x) = y := by
  let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans
    (RatFunc.algEquivOfTranscendental y hy)
  refine ⟨(K⟮y⟯).val.comp e.toAlgHom,?_⟩
  change ((e (AdjoinSimple.gen K x) : K⟮y⟯) : S) = y
  rw [show e = _ from rfl,AlgEquiv.trans_apply,
    RatFunc.algEquivOfTranscendental_symm_gen,RatFunc.algEquivOfTranscendental_X]

theorem clear_scalar (j : B →ₐ[K] S) {g : B} (ρ : K⟮x⟯ →ₐ[K] S)
    (hρ : ρ (AdjoinSimple.gen K x) = j g) (c : K⟮x⟯) :
    ∃ a b : K[X], b ≠ 0 ∧ j (aeval g b) ≠ 0 ∧ ρ c * j (aeval g b) = j (aeval g a) := by
  obtain ⟨a,b,hb,he⟩ := rational_fraction c
  have H (P : K[X]) : j (aeval g P) = ρ (aeval (AdjoinSimple.gen K x) P) := by
    rw [← aeval_algHom_apply,← aeval_algHom_apply,hρ]
  refine ⟨a,b,fun h ↦ hb (by rw [h,map_zero]),?_,?_⟩
  · rw [H]
    exact (map_eq_zero_iff ρ ρ.injective).not.mpr hb
  · rw [H,H,← map_mul,he]

theorem clear_value (j : B →ₐ[K] S) {g : B} (ρ : K⟮x⟯ →ₐ[K] S)
    (hρ : ρ (AdjoinSimple.gen K x) = j g) (Y : ι → B) (U : MvPolynomial ι K⟮x⟯) :
    ∃ (M : B) (b : K[X]), b ≠ 0 ∧
      MvPolynomial.aevalTower ρ (j ∘ Y) U * j (aeval g b) = j M := by
  let φ := MvPolynomial.aevalTower ρ (j ∘ Y)
  change ∃ M b, b ≠ (0 : K[X]) ∧ φ U * j (aeval g b) = j M
  induction U using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨u,v,hv,-,he⟩ := clear_scalar j ρ hρ a
    exact ⟨aeval g u,v,hv,by rw [show φ = _ from rfl,MvPolynomial.aevalTower_C,he]⟩
  | add P Q hp hq =>
    obtain ⟨M,u,hu,he⟩ := hp
    obtain ⟨N,v,hv,hf⟩ := hq
    refine ⟨M * aeval g v + N * aeval g u,u*v,mul_ne_zero hu hv,?_⟩
    rw [map_add,map_mul,map_mul,add_mul,← mul_assoc,he,mul_comm (j (aeval g u)),
      ← mul_assoc,hf,map_add,map_mul,map_mul]
  | mul_X P i hp =>
    obtain ⟨M,u,hu,he⟩ := hp
    refine ⟨M * Y i,u,hu,?_⟩
    rw [map_mul,mul_right_comm,he,map_mul,show φ = _ from rfl,MvPolynomial.aevalTower_X]
    rfl

theorem clear_norm (j : B →ₐ[K] S) (hj : Function.Injective j) {g : B}
    (ρ : K⟮x⟯ →ₐ[K] S) (hρ : ρ (AdjoinSimple.gen K x) = j g)
    (Y : ι → B) (U V : MvPolynomial ι K⟮x⟯) (P : K[X])
    (c : K⟮x⟯) (hc : c ≠ 0) (f : B)
    (h : let ψ := MvPolynomial.aevalTower ρ (j ∘ Y)
         ψ U ^ 2 - j (aeval g P) * ψ V ^ 2 = ρ c * j f) :
    ∃ (M N : B) (h : K[X]), h ≠ 0 ∧ M^2 - aeval g P * N^2 = aeval g h * f := by
  obtain ⟨A,u,hu,hA⟩ := clear_value j ρ hρ Y U
  obtain ⟨B',v,hv,hB⟩ := clear_value j ρ hρ Y V
  obtain ⟨a,b,hb,hb',ha⟩ := clear_scalar j ρ hρ c
  have ha' : a ≠ 0 := by
    intro he
    rw [he,map_zero,map_zero] at ha
    exact mul_ne_zero ((map_eq_zero_iff ρ ρ.injective).not.mpr hc) hb' ha
  refine ⟨A * aeval g (v*b),B' * aeval g (u*b), a*b*(u*v)^2,
    mul_ne_zero (mul_ne_zero ha' hb) (pow_ne_zero _ (mul_ne_zero hu hv)), hj ?_⟩
  simp only [map_sub,map_pow,map_mul,← hA,← hB,← ha]
  dsimp only at h
  linear_combination (j (aeval g u) * j (aeval g v) * j (aeval g b))^2 * h

theorem norm_on_cylinder [IsAlgClosed K] [CharZero K] {p q d n : ℕ}
    (hx : Transcendental K x) {g : B} (φ : Base K p q d n →ₐ[K] B)
    (hφ : φ (marked K p q d n) = g) (j : B →ₐ[K] S) (hj : Function.Injective j)
    (hg : Transcendental K (j g)) (u : Base K p q d n) (hu : φ u ≠ 0)
    (χ : MvPolynomial (Vars n) K⟮x⟯ →ₐ[K⟮x⟯] R)
    (hτ : AdjoinSimple.gen K x ≠ 0)
    (hk : ∀ a, χ a = 0 ↔ substitute p q d n K hτ u ∣ a)
    (hfrac : ∀ z : R, ∃ a b, χ b ≠ 0 ∧ χ b * z = χ a)
    (E : IntermediateField K⟮x⟯ R) [FiniteDimensional K⟮x⟯ E]
    (hd : Module.finrank K⟮x⟯ E = 2) :
    ∃ (P h : K[X]) (M N : B), Squarefree P ∧ 0 < P.natDegree ∧
      IsSquare (aeval x P) ∧ h ≠ 0 ∧ M^2 - aeval g P * N^2 = aeval g h * φ u := by
  obtain ⟨ρ,hρ⟩ := rational_embedding hx hg
  let ψ := MvPolynomial.aevalTower ρ (j ∘ φ ∘ coordinates K p q d n)
  have he : ψ (substitute p q d n K hτ u) = j (φ u) :=
    substitute_apply hτ ρ (j.comp φ) (by rw [AlgHom.comp_apply,hφ,hρ]) u
  have hn : substitute p q d n K hτ u ≠ 0 := by
    intro h
    rw [h,map_zero] at he
    exact hu ((map_eq_zero_iff _ hj).mp he.symm)
  obtain ⟨P,c,U,V,hP,hp,hs,hc,h⟩ := squarefree_norm hn χ hk hfrac E hd
  have H := congrArg ψ h
  rw [map_sub,map_pow,map_mul,map_pow,map_mul,he,show ψ = _ from rfl,
    MvPolynomial.aevalTower_C,MvPolynomial.aevalTower_C,← aeval_algHom_apply,hρ,
    aeval_algHom_apply] at H
  obtain ⟨M,N,h,hh,heq⟩ := clear_norm j hj ρ hρ (φ ∘ coordinates K p q d n) U V P c hc (φ u) H
  exact ⟨P,h,M,N,hP,hp,hs,hh,heq⟩

end KorasRussell.PolynomialCover.Curves
