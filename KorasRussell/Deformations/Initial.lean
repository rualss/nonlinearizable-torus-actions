module

public import KorasRussell.Deformations.Approximation

/-! # The initial weighted scaling and the first-order obstruction -/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] {p q d e : ℕ} {P Q : Trio k} {c : k}

def scaleMap (p q : ℕ) (c : k) : Ambient k →ₐ[k] Ambient k :=
  aeval ![X 0,X 1,C c^q*X 2,C c^p*X 3]

theorem scale_comp (p q : ℕ) {b : k} (h : c*b = 1) :
    (scaleMap p q b).comp (scaleMap p q c) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [scaleMap,← mul_assoc,← mul_pow,← C_mul,h]

def scale (p q : ℕ) (hc : c ≠ 0) : Auto k :=
  AlgEquiv.ofAlgHom (scaleMap p q c) (scaleMap p q c⁻¹)
    (scale_comp _ _ (inv_mul_cancel₀ hc)) (scale_comp _ _ (mul_inv_cancel₀ hc))

theorem scale_equation (p q e : ℕ) (P : Trio k) (hc : c ≠ 0) :
    scale p q hc (equation p q e P) =
      C c^(p*q)*(X 2^p + X 3^q) + X 0*at3 P (X 0) (C c^q*X 2) (C c^p*X 3) + X 0^e*X 1 := by
  change scaleMap p q c _ = _
  rw [equation_map]
  simp [scaleMap,form,mul_pow,← pow_mul,Nat.mul_comm q p,mul_add]

theorem at_origin (Q : Trio k) (Z T : Ambient k) :
    X 0 ∣ at3 Q (X 0) Z T - at3 Q 0 Z T := by
  apply congr_generators (aeval ![X 0,Z,T]) (aeval ![0,Z,T]) _ Q
  intro i
  fin_cases i <;> simp

theorem residual_lift (h : matchAt p q Q P c) :
    at3 P (X 0) (C c^q*X 2) (C c^p*X 3) - C c^(p*q)*at3 Q (X 0) (X 2) (X 3)
      ∈ residual k p q := by
  let I := residual k p q
  let φ : Plane k →ₐ[k] Ambient k := aeval ![X 2,X 3]
  obtain ⟨A,B,hAB⟩ := Ideal.mem_span_pair.mp h
  have H := congrArg φ hAB
  simp only [map_add,map_sub,map_mul,map_pow,map_at3,map_zero,φ,aeval_C,aeval_X,
    algebraMap_eq,Matrix.cons_val_zero,Matrix.cons_val_one] at H
  have h₀ : at3 P (0 : Ambient k) (C c ^ q*X 2) (C c ^ p*X 3) -
      C c^(p*q)*at3 Q 0 (X 2) (X 3) ∈ I := by
    rw [← H]
    exact I.add_mem (I.mul_mem_left _ residual_z) (I.mul_mem_left _ residual_t)
  have h₁ := I.mem_of_dvd (at_origin P (C c ^ q*X 2) (C c ^ p*X 3)) residual_x
  have h₂ := I.mem_of_dvd (at_origin Q (X 2) (X 3)) residual_x
  convert I.sub_mem (I.add_mem h₁ h₀) (I.mul_mem_left (C c^(p*q)) h₂) using 1
  ring

theorem prepare_initial (hd : 2 ≤ d) (he : 2 ≤ e) (hc : c ≠ 0) (h : matchAt p q Q P c) :
    Prepared p q 1 (equation p q d Q) (C c⁻¹^(p*q)*equation p q e P) := by
  let I := residual k p q
  let b : Ambient k := C c⁻¹^(p*q)
  let a : Ambient k := C c^(p*q)
  let F : Ambient k := at3 P (X 0) (C c^q*X 2) (C c^p*X 3)
  let G : Ambient k := at3 Q (X 0) (X 2) (X 3)
  have hab : b*a=1 := by
    rw [show b = _ from rfl,show a = _ from rfl,← mul_pow,← map_mul,inv_mul_cancel₀ hc,map_one,one_pow]
  let R := b*(F-a*G) + (b*X 0^(e-1)-X 0^(d-1))*X 1
  have hs : scale p q hc (X 0) = X 0 := aeval_X _ _
  refine ⟨scale p q hc,1,R,hs,by simp,?_,?_⟩
  · have hb : scale p q hc (C c⁻¹) = C c⁻¹ := (scale p q hc).commutes _
    rw [map_mul,map_pow,hb,scale_equation,one_mul,pow_one,equation,form]
    change b*(a*(X 2^p+X 3^q)+X 0*F+X 0^e*X 1) =
      X 2^p+X 3^q+X 0*G+X 0^d*X 1 + X 0*R
    have H (l : ℕ) (hl : 2 ≤ l) : (X 0 : Ambient k)^l = X 0^(l-1)*X 0 := by
      rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    unfold R
    rw [H d hd,H e he]
    linear_combination (X 2^p+X 3^q+X 0*G)*hab
  · have H (l : ℕ) (hl : 2 ≤ l) : X 0^(l-1) ∈ I :=
      I.mem_of_dvd (dvd_pow_self _ (by omega : l-1 ≠ 0)) residual_x
    exact I.add_mem (I.mul_mem_left b (residual_lift h))
      (I.mul_mem_right _ (I.sub_mem (I.mul_mem_left b (H e he)) (H d hd)))

end KorasRussell.Deformations
