module

public import KorasRussell.Deformations.Residual

/-!
# Effect of the two kinds of polynomial motion

An additive displacement of order n controls the Jacobian ideal at
order n. A weighted displacement of order n multiplies the equation by
a unit modulo the chosen truncation and controls the residual class
at order n+1.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {R : Type*} [CommRing R] {k : Type*} [Field k]
  {p q d n : ℕ}

theorem weighted_power (I : Ideal R) (x z h a r : R) (hx : x ∈ I)
    (hz : z^(p-1) ∈ I) (ha : p*a=1) (hn : 0 < n) :
    ∃ E ∈ I, (z+x^n*(z*a*h+x*r))^p = (1+x^n*h)*z^p + x^(n+1)*E := by
  let u := 1+x^n*(a*h)
  have he : z+x^n*(z*a*h+x*r) = z*u + x^(n+1)*r := by unfold u; rw [pow_succ]; ring
  obtain ⟨A,hA⟩ := power_expansion (x^n) 1 (a*h) p
  have hU : u^p = 1+x^n*(h+x^n*A) := by
    unfold u
    rw [hA,one_pow,one_pow,mul_one,← mul_assoc,ha,one_mul]
  obtain ⟨B,hB⟩ := power_expansion (x^(n+1)) (z*u) r p
  obtain ⟨b,hb⟩ := dvd_pow_self x hn.ne'
  refine ⟨z^p*b*A + (p*(z*u)^(p-1)*r + x^(n+1)*B),?_,?_⟩
  · have h₁ : z^p ∈ I := by
      exact I.mem_of_dvd (pow_dvd_pow z (Nat.sub_le p 1)) hz
    have h₂ : (z*u)^(p-1) ∈ I := by
      rw [mul_pow]
      exact I.mul_mem_right _ hz
    exact I.add_mem (I.mul_mem_right _ (I.mul_mem_right _ h₁))
      (I.add_mem (I.mul_mem_right _ (I.mul_mem_left _ h₂))
        (I.mul_mem_right _ (I.mem_of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _)) hx)))
  · rw [he,hB,mul_pow,hU,pow_succ x n,hb]
    ring

theorem perturbed_power (x z b r : R) (p : ℕ) (hn : 0 < n) :
    ∃ E, (z+x^n*(b+x*r))^p = z^p+x^n*(p*z^(p-1)*b+x*E) := by
  obtain ⟨A,hA⟩ := power_expansion (x^n) z (b+x*r) p
  obtain ⟨a,ha⟩ := dvd_pow_self x hn.ne'
  refine ⟨p*z^(p-1)*r+a*A,?_⟩
  rw [hA,ha]
  ring

theorem additive_motion [CharZero k] (Q : Trio k) (B D : Ambient k) (p q : ℕ)
    (hd : 0 < d) (hn : 0 < n) :
    ∃ (e : Auto k) (E : Ambient k), e (X 0) = X 0 ∧ (∀ f, X 0 ∣ e f - f) ∧
      e (equation p q d Q) = equation p q d Q +
        X 0^n*((p:Ambient k)*X 2^(p-1)*B + (q:Ambient k)*X 3^(q-1)*D + X 0*E) := by
  obtain ⟨e,he,h,⟨u,hu⟩,v,hv⟩ := realize hn B D
  obtain ⟨s,hs⟩ := perturbed_power (X 0) (X 2) B u p hn
  obtain ⟨r,hr⟩ := perturbed_power (X 0) (X 3) D v q hn
  obtain ⟨b,hb⟩ := h (at3 Q (X 0) (X 2) (X 3))
  obtain ⟨c,hc⟩ := h (X 1)
  obtain ⟨a,ha⟩ := dvd_pow_self (X 0 : Ambient k) hd.ne'
  refine ⟨e,s+r+b+a*c,he,fun f => (dvd_pow_self _ hn.ne').trans (h f),?_⟩
  unfold equation form
  rw [map_add,map_add,map_add,map_mul,map_mul,map_pow,map_pow,map_pow,hu,hv,he,hs,hr]
  rw [ha]
  linear_combination X 0 * hb + X 0 * a * hc

theorem weighted_motion [CharZero k] (Q : Trio k) (a b : Ambient k)
    (ha : p*a = 1) (hb : q*b = 1) (hd : 2 ≤ d) (hn : 0 < n) :
    ∃ U V : Ambient k, ∀ h : Ambient k, ∃ (e : Auto k) (E : Ambient k),
      e (X 0) = X 0 ∧ (∀ f, X 0 ∣ e f - f) ∧ E ∈ residual k p q ∧
      e (equation p q d Q) = (1+X 0^n*h)*equation p q d Q +
        X 0^(n+1)*(h*(X 2*U+X 3*V-at3 Q (X 0) (X 2) (X 3))+E) := by
  obtain ⟨U,V,H⟩ := slope Q
  refine ⟨a*U,b*V,fun h => ?_⟩
  obtain ⟨e,he,h',⟨u,hu⟩,v,hv⟩ := realize hn (X 2*a*h) (X 3*b*h)
  let I := residual k p q
  obtain ⟨s,hs,hs'⟩ := weighted_power I (X 0) (X 2) h a u residual_x residual_z ha hn
  obtain ⟨r,hr,hr'⟩ := weighted_power I (X 0) (X 3) h b v residual_x residual_t hb hn
  obtain ⟨c,hc⟩ := h' (X 1)
  obtain ⟨w,hw⟩ := dvd_pow_self (X 0 : Ambient k) hn.ne'
  obtain ⟨l,hl⟩ := pow_dvd_pow (X 0 : Ambient k) hd
  obtain ⟨J,hJ⟩ := H (X 0^n) (X 2*a*h+X 0*u) (X 3*b*h+X 0*v)
  let K := U*u + V*v + w*J + l*(c-h*X 1)
  refine ⟨e,s+r+X 0*K,he,fun f => (dvd_pow_self _ hn.ne').trans (h' f),
    I.add_mem (I.add_mem hs hr) (I.mul_mem_right _ residual_x),?_⟩
  change e.toAlgHom (equation p q d Q) = _
  rw [equation_map]
  change form p q d Q (e (X 0)) (e (X 1)) (e (X 2)) (e (X 3)) = _
  rw [he,hu,hv,form,hs',hr',hJ,show e (X 1) = X 1 + X 0^n*c by linear_combination hc]
  unfold equation form K
  rw [hl,pow_succ (X 0) n,hw]
  ring

end KorasRussell.Deformations
