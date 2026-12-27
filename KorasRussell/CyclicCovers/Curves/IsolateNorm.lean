module

public import KorasRussell.CyclicCovers.Curves.ScalarNorm

/-!
# Isolating the centred norm

Write the even pair of a binary norm as r(U,V) with coprime components.
The relation U A = P V B on the odd pair implies that the norm of
(U,V) divides P times the original right hand side. Multiplying by this
auxiliary norm leaves only the product of the two radicands.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Curves

variable {L : Type*} [Field L]

theorem reduce_pair {A B : L[X]} (h : ¬ (A = 0 ∧ B = 0)) :
    ∃ r U V : L[X], r ≠ 0 ∧ IsCoprime U V ∧ A = r*U ∧ B = r*V := by
  by_cases hb : B = 0
  · have ha : A ≠ 0 := fun ha ↦ h ⟨ha,hb⟩
    exact ⟨A,1,0,ha,isCoprime_one_left,by rw [mul_one],by rw [mul_zero,hb]⟩
  let := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid L[X]))
  refine ⟨gcd A B,A / gcd A B,B / gcd A B,(gcd_eq_zero_iff A B).not.mpr h,
    isCoprime_div_gcd_div_gcd hb,?_,?_⟩
  · exact (EuclideanDomain.mul_div_cancel' ((gcd_eq_zero_iff A B).not.mpr h) (gcd_dvd_left A B)).symm
  · exact (EuclideanDomain.mul_div_cancel' ((gcd_eq_zero_iff A B).not.mpr h) (gcd_dvd_right A B)).symm

theorem norm_identities {r U V A B P D H : L[X]}
    (hc : IsCoprime U V) (he : U*A = P*V*B)
    (h : ((r*U)^2 - P*(r*V)^2) + D*(A^2-P*B^2) = H) :
    let E := U^2 - P*V^2
    E ∣ P*H ∧ (r*E)^2 - P*D*(U*B-V*A)^2 = E*H := by
  let E := U^2 - P*V^2
  have he2 : (U*A)^2 = (P*V*B)^2 := congrArg (· ^ 2) he
  have hu : E ∣ U^2 * (P*H) := by
    refine ⟨P * ((r*U)^2 - P*D*B^2),?_⟩
    unfold E
    linear_combination -U^2 * P * h + P * D * he2
  have hv : E ∣ V^2 * (P*H) := by
    refine ⟨P * (r*V)^2 - D*A^2,?_⟩
    unfold E
    linear_combination -V^2 * P * h + D * he2
  constructor
  · obtain ⟨s,t,hst⟩ : IsCoprime (U^2) (V^2) := hc.pow
    have H' := dvd_add (dvd_mul_of_dvd_right hu s) (dvd_mul_of_dvd_right hv t)
    rw [← mul_assoc s, ← mul_assoc t, ← add_mul, hst, one_mul] at H'
    exact H'
  · linear_combination (U^2 - P*V^2)*h - D*(U*A-P*V*B)*he

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra K L]

theorem not_dvd_scalar {D : L[X]} (hd : 0 < D.natDegree)
    (hne : ∀ a : K, eval (algebraMap K L a) D ≠ 0) {h : K[X]} (hh : h ≠ 0) :
    ¬ D ∣ h.map (algebraMap K L) := by
  intro H
  obtain ⟨d,Q,hd',_,he⟩ := scalar_divisor hh H
  rw [he,natDegree_C_mul hd',natDegree_map] at hd
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root Q (by
    simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hd.ne')
  exact hne a (by rw [he,eval_mul,eval_map,eval₂_at_apply,ha.eq_zero,map_zero,mul_zero])

theorem isolate_norm [CharZero K] {D U V A B : L[X]} {f : L} {P h : K[X]}
    (hd : 0 < D.natDegree) (hne : ∀ a : K, eval (algebraMap K L a) D ≠ 0)
    (hf : f ≠ 0) (hp : Squarefree P) (hpos : 0 < P.natDegree) (hh : h ≠ 0)
    (he : U*A = P.map (algebraMap K L) * V*B)
    (hH : U^2 - P.map (algebraMap K L) * V^2 + D*(A^2-P.map (algebraMap K L)*B^2) =
      h.map (algebraMap K L) * C f) :
    ∃ (M N : L[X]) (H : K[X]), H ≠ 0 ∧
      M^2 - P.map (algebraMap K L) * D * N^2 = H.map (algebraMap K L) * C f := by
  have hf' : IsUnit (C f) := (isUnit_iff_ne_zero.mpr hf).map _
  have hn : ¬ (U = 0 ∧ V = 0) := by
    rintro ⟨rfl,rfl⟩
    rw [sq,zero_mul,mul_zero,sub_zero,zero_add] at hH
    exact not_dvd_scalar hd hne hh (hf'.dvd_mul_right.mp ⟨_,hH.symm⟩)
  obtain ⟨r,u,v,hr,hc,rfl,rfl⟩ := reduce_pair hn
  rw [mul_assoc, mul_left_comm _ r, mul_assoc r, mul_right_inj' hr] at he
  obtain ⟨hdv,h₁⟩ := norm_identities hc he hH
  rw [← mul_assoc, ← Polynomial.map_mul, hf'.dvd_mul_right] at hdv
  obtain ⟨d,Q,hd',hq,h₂⟩ := scalar_divisor (mul_ne_zero hp.ne_zero hh) hdv
  obtain ⟨s,hs⟩ := scalar_norm hp hpos hc h₂
  have hs' : s ≠ 0 := left_ne_zero_of_mul (hs ▸ hd')
  let E := u^2 - P.map (algebraMap K L) * v^2
  refine ⟨C s⁻¹ * (r*E),C s⁻¹ * (u*B-v*A),Q*h,mul_ne_zero hq hh,?_⟩
  rw [mul_pow (C s⁻¹),mul_pow (C s⁻¹), mul_left_comm _ (C s⁻¹ ^ 2), ← mul_sub]
  unfold E
  rw [h₁,h₂,← mul_assoc,← mul_assoc,← mul_assoc,← map_pow,← map_mul,hs,← sq,
    ← mul_pow,inv_mul_cancel₀ hs',one_pow,map_one,one_mul,Polynomial.map_mul]

end KorasRussell.PolynomialCover.Curves
