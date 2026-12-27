module

public import KorasRussell.Deformations.Motion

/-!
# Finite approximation by axis-preserving automorphisms

The induction uses only a prescribed finite order. A weighted
displacement brings the next error into the residual ideal. An
additive displacement then removes the error at that order.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] {p q d n : ℕ} {Q : Trio k} {g : Ambient k}

def Approx (n : ℕ) (f g : Ambient k) : Prop :=
  ∃ (e : Auto k) (U E : Ambient k), e (X 0) = X 0 ∧ X 0 ∣ U-1 ∧ e g = U*f+X 0^n*E

def Prepared (p q n : ℕ) (f g : Ambient k) : Prop :=
  ∃ (e : Auto k) (U E : Ambient k), e (X 0) = X 0 ∧ X 0 ∣ U-1 ∧
    e g = U*f+X 0^n*E ∧ E ∈ residual k p q

theorem congr_one {U : Ambient k} (h : X 0 ∣ U-1)
    {e : Auto k} (he : ∀ f, X 0 ∣ e f - f) : X 0 ∣ e U - 1 := by
  simpa only [sub_add_sub_cancel] using dvd_add (he U) h

theorem scalar_inverse [CharZero k] (hn : 0 < n) :
    (n:Ambient k)*C (n:k)⁻¹ = 1 := by
  rw [← map_natCast (C : k →+* Ambient k) n,← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),map_one]

theorem additive_solution [CharZero k] (hp : 0 < p) (hq : 0 < q)
    {E : Ambient k} (hE : E ∈ residual k p q) :
    ∃ B D : Ambient k, X 0 ∣ E + ((p:Ambient k)*X 2^(p-1)*B + (q:Ambient k)*X 3^(q-1)*D) := by
  obtain ⟨r,s,hs,hr⟩ := Ideal.mem_span_insert.mp hE
  obtain ⟨v,w,hw⟩ := Ideal.mem_span_pair.mp hs
  refine ⟨-C (p:k)⁻¹*v,-C (q:k)⁻¹*w,r,?_⟩
  have ha := scalar_inverse (k := k) hp
  have hb := scalar_inverse (k := k) hq
  linear_combination hr - hw - X 2^(p-1)*v*ha - X 3^(q-1)*w*hb

theorem adjust {R : Type*} [CommRing R] {x E F W u : R} (h : x ∣ E+W)
    (he : x ∣ F-E) (hu : x ∣ u-1) (r : R) : x ∣ u*(W+x*r)+F := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨c,hc⟩ := he
  obtain ⟨a,ha⟩ := hu
  exact ⟨b+c+a*W+u*r,by linear_combination hb + hc + W*ha⟩

theorem Prepared.improve [CharZero k] (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) (hn : 0 < n)
    (h : Prepared p q n (equation p q d Q) g) : Approx (n+1) (equation p q d Q) g := by
  obtain ⟨e,U,E,he,hu,hh,hE⟩ := h
  obtain ⟨B,D,h⟩ := additive_solution hp hq hE
  obtain ⟨a,R,ha,ha',hR⟩ := additive_motion Q B D p q hd hn
  have hu' := congr_one hu ha'
  obtain ⟨s,hs⟩ := adjust h (ha' E) hu' R
  refine ⟨e.trans a,a U,s,by rw [AlgEquiv.trans_apply,he,ha],hu',?_⟩
  rw [AlgEquiv.trans_apply,hh,map_add,map_mul,map_mul,map_pow,ha,hR,pow_succ]
  linear_combination X 0^n*hs

theorem adjust_residual {R : Type*} [CommRing R] {U E F W D x : R}
    (I : Ideal R) (hx : x ∈ I) (hu : x ∣ U-1) (he : x ∣ F-E)
    (h : E+W ∈ I) (hd : D ∈ I) : U*(W+D)+F ∈ I := by
  have h₁ := I.mem_of_dvd hu hx
  have h₂ := I.mem_of_dvd he hx
  have h₃ := I.add_mem (I.add_mem h h₂) (I.add_mem (I.mul_mem_right W h₁) (I.mul_mem_left U hd))
  convert h₃ using 1
  ring

theorem Approx.prepare [CharZero k] (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (hn : 0 < n)
    (hQ : originValue Q ≠ 0) (h : Approx (n+1) (equation p q d Q) g) :
    Prepared p q (n+1) (equation p q d Q) g := by
  obtain ⟨e,U,E,he,hu,hh⟩ := h
  obtain ⟨A,B,H⟩ := weighted_motion Q _ _ (scalar_inverse hp) (scalar_inverse hq) hd hn
  obtain ⟨b,hb⟩ := residual_one p q E A B Q hQ
  obtain ⟨a,D,ha,ha',hD,heq⟩ := H b
  let W := b*(X 2*A+X 3*B-at3 Q (X 0) (X 2) (X 3))
  have hu' := congr_one hu ha'
  refine ⟨e.trans a,a U * (1+X 0^n*b),a U*(W+D)+a E,
    by rw [AlgEquiv.trans_apply,he,ha],?_,?_,
    adjust_residual _ residual_x hu' (ha' E) hb hD⟩
  · obtain ⟨u,h⟩ := hu'
    obtain ⟨l,hl⟩ := dvd_pow_self (X 0 : Ambient k) hn.ne'
    refine ⟨u+a U*l*b,?_⟩
    rw [hl]
    linear_combination h
  · rw [AlgEquiv.trans_apply,hh,map_add,map_mul,map_mul,map_pow,ha,heq]
    unfold W
    ring

theorem approximate [CharZero k] (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d)
    (hQ : originValue Q ≠ 0) (h : Prepared p q 1 (equation p q d Q) g)
    (n : ℕ) (hn : 2 ≤ n) : Approx n (equation p q d Q) g := by
  induction n, hn using Nat.le_induction with
  | base => exact h.improve hp hq (by omega) (by decide)
  | succ n hn ih =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact (ih.prepare hp hq hd (by omega) hQ).improve hp hq (by omega) (by omega)

end KorasRussell.Deformations
