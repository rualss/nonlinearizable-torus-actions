module

public import KorasRussell.Deformations.Modification
public import KorasRussell.Deformations.Initial
public import KorasRussell.Cylinders.Stabilization

/-! # Exact comparison of the two modifications after one stabilization -/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k R : Type*} [Field k] [CommRing R] {p q d e N : ℕ} {P Q : Trio k}

theorem cancel_perturbation {x u f : R} (h : x ∣ u-1) (n : ℕ) :
    x^n ∣ u*f ↔ x^n ∣ f := by
  refine ⟨?_,fun h => dvd_mul_of_dvd_right h _⟩
  induction n with
  | zero => simp
  | succ n ih =>
    intro H
    have H' := ih ((pow_dvd_pow x (Nat.le_succ n)).trans H)
    have h₁ : x^(n+1) ∣ (u-1)*f := by
      rw [pow_succ']
      exact mul_dvd_mul h H'
    simpa only [sub_mul,one_mul,sub_sub_cancel] using dvd_sub H h₁

theorem transfer [Algebra k R] (θ : Auto k) (U V a : Ambient k) (ha : IsUnit a)
    (hu : X 0 ∣ U-1)
    (he : θ (a * equation p q e P) = U * equation p q d Q + X 0^N*V)
    (f : Ambient k →ₐ[k] R) :
    f (X 0)^N ∣ f (θ (equation p q e P)) ↔ f (X 0)^N ∣ f (equation p q d Q) := by
  have H := congrArg f he
  rw [map_mul,map_mul,map_add,map_mul,map_mul,map_pow] at H
  have hunit := (ha.map θ).map f
  have hU := map_dvd f hu
  rw [map_sub,map_one] at hU
  have heq : f (X 0)^N ∣ f (θ a)*f (θ (equation p q e P)) ↔
      f (X 0)^N ∣ f (θ (equation p q e P)) := by
    refine ⟨fun h => ?_,fun h => dvd_mul_of_dvd_right h _⟩
    obtain ⟨w,hw⟩ := hunit
    rw [← hw] at h
    simpa only [← mul_assoc,Units.inv_mul,one_mul] using dvd_mul_of_dvd_right h (↑w⁻¹ : R)
  rw [← heq,H,dvd_add_left (dvd_mul_right _ _)]
  exact cancel_perturbation hU N

theorem inc_composite [Algebra k R] (hN : d ≤ N) (hq : 0 < q) (hd : 0 < d)
    (θ : Auto k) (F : OneCylinder p q d Q →ₐ[k] R) (G : R →ₐ[k] OneCylinder p q d Q)
    (j : Ambient k →ₐ[k] R)
    (hf : F.comp (inclusion p q d Q N) = j.comp θ.toAlgHom)
    (hg : G.comp j = (inclusion p q d Q N).comp θ.symm.toAlgHom) :
    G.comp F = AlgHom.id k _ := by
  refine inclusion_ext (p := p) (q := q) (Q := Q) (R := OneCylinder p q d Q)
    (F := G.comp F) (G := AlgHom.id k _) hN ?_ ?_
  · rw [AlgHom.comp_assoc,hf,← AlgHom.comp_assoc,hg,AlgHom.comp_assoc,
      AlgEquiv.symm_comp,AlgHom.comp_id,AlgHom.id_comp]
  · exact inc_regular Q p q d hq hd

theorem from_approximation (hq : 0 < q) (hd : 0 < d) (he : 0 < e)
    (hN : d ≤ N) (hN' : e ≤ N) {a : Ambient k} (ha : IsUnit a)
    (h : Approx N (equation p q d Q) (a * equation p q e P)) :
    ∃ φ : OneCylinder p q e P ≃ₐ[k] OneCylinder p q d Q,
      φ (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q) := by
  obtain ⟨θ,U,V,ht,hu,hθ⟩ := h
  let i := inclusion p q d Q N
  let j := inclusion p q e P N
  have hi : i (X 0)^N ∣ i (equation p q d Q) := by
    rw [show i = _ from rfl,inc_x,inc_equation _ _ _ _ _ hN]
    exact dvd_mul_right _ _
  have hj : j (X 0)^N ∣ j (equation p q e P) := by
    rw [show j = _ from rfl,inc_x,inc_equation _ _ _ _ _ hN']
    exact dvd_mul_right _ _
  have h₁ := (transfer (R := OneCylinder p q d Q) θ U V a ha hu hθ i).mpr hi
  have h₂ := (transfer (R := OneCylinder p q e P) θ U V a ha hu hθ
    (j.comp θ.symm.toAlgHom)).mp (by
      simp only [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.symm_apply_apply,
        show θ.symm (X 0) = X 0 from θ.symm_apply_eq.mpr ht.symm]
      exact hj)
  obtain ⟨F,hF⟩ := extend_inclusion (R := OneCylinder p q d Q) (Q := P) hN'
    (i.comp θ.toAlgHom) (by rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,ht]; exact h₁)
  obtain ⟨G,hG⟩ := extend_inclusion (R := OneCylinder p q e P) (Q := Q) hN
    (j.comp θ.symm.toAlgHom) h₂
  have hFG := inc_composite (R := OneCylinder p q e P) hN hq hd θ.symm G F j hG hF
  have hGF := inc_composite (R := OneCylinder p q d Q) hN' hq he θ F G i hF hG
  refine ⟨AlgEquiv.ofAlgHom F G hFG hGF,?_⟩
  have H := DFunLike.congr_fun hF (X 0)
  rw [AlgHom.comp_apply,inc_x,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,ht] at H
  exact H.trans (inc_x _ _ _ _ _)

theorem sufficient [CharZero k] (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hQ : originValue Q ≠ 0) {c : k} (hc : c ≠ 0) (h : matchAt p q Q P c) :
    ∃ φ : Polynomial (Base p q e P) ≃ₐ[k] Polynomial (Base p q d Q),
      φ (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q) := by
  have H := approximate hp hq hd hQ (prepare_initial hd he hc h) (d+e) (by omega)
  exact from_approximation hq (by omega) (by omega) (by omega) (by omega)
    (((isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map C).pow _) H

end KorasRussell.Deformations
