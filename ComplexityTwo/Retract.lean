module

public import ComplexityTwo.Roots
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Tactic.FinCases

/-!
Parts of §§18–19. The correction polynomial for Θ can equally be taken
from finitely many inverse-root iterations. The last theorem descends
a retraction over D(u) to an actual ring section in four variables.
-/
@[expose] public section

namespace ComplexityTwo.Retract
noncomputable section
open MvPolynomial

variable {R : Type*} [CommRing R]

theorem power_divisor (w y z : R) (m n d : ℕ) :
    let A := y^m*w^n
    let P := A*z
    let H := w*y*z^d*(1-A^d)
    P^d ∣ H^(d*(max m n+1)) := by
  intro A P H
  let N := d*(max m n+1)
  have hm : m*d ≤ N := by
    dsimp only [N]
    rw [Nat.mul_comm m]
    exact Nat.mul_le_mul_left d (by omega)
  have hn : n*d ≤ N := by
    dsimp only [N]
    rw [Nat.mul_comm n]
    exact Nat.mul_le_mul_left d (by omega)
  have hz : d ≤ d*N := by
    by_cases h : d=0
    · simp [h]
    have hn' : 1 ≤ N := Nat.pos_of_ne_zero (Nat.mul_ne_zero h (Nat.succ_ne_zero _))
    exact Nat.le_mul_of_pos_right _ hn'
  change (y^m*w^n*z)^d ∣ (w*y*z^d*(1-A^d))^N
  rw [mul_pow,mul_pow,mul_pow,mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
  rw [mul_comm (w^N) (y^N)]
  exact (mul_dvd_mul (mul_dvd_mul (pow_dvd_pow y hm) (pow_dvd_pow w hn))
    (pow_dvd_pow z hz)).mul_right _

/-- K=1+wy x₀^(d−1), P=A x₀ and H=K−1−wyP^(d−1).
The exponent d here is the exponent in the paper minus one. -/
theorem theta {P K H w y A B C' x z t : R} {p q d N : ℕ}
    (hn : IsUnit ((p*q : ℕ) : R))
    (hp : B^p=A*y) (hq : C'^q=A*w) (hP : P=A*x)
    (hK : K=1+w*y*x^d) (hH : H=K-1-w*y*P^d) (hd : P^d ∣ H^N) :
    ∃ L U : R, (H ∣ L-1) ∧ K*L^(p*q)-1=P^d*U ∧
      P+U*P^(d+1)+(B*z*L^q)^p+(C'*t*L^p)^q =
        A*L^(p*q)*(x+w*t^q+y*z^p+w*y*x^(d+1)) := by
  let L := Roots.rootStep (1+H) (isUnit_iff_exists_inv.mp hn).choose (p*q) N
  have hh : H ∣ 1+H-1 := by simp
  have he : H ∣ L-1 ∧ H^N ∣ (1+H)*L^(p*q)-1 :=
    Roots.rootStep_bound hh (isUnit_iff_exists_inv.mp hn).choose_spec N
  obtain ⟨u,hu⟩ := dvd_trans hd he.2
  have hdiv : P^d ∣ K*L^(p*q)-1 := by
    exact ⟨u+w*y*L^(p*q), by linear_combination hu - L^(p*q)*hH⟩
  obtain ⟨U,hU⟩ := hdiv
  refine ⟨L,U,he.1,hU,?_⟩
  rw [pow_succ P d, mul_pow, mul_pow, hp, ← pow_mul L, Nat.mul_comm q p, mul_pow, mul_pow,
    hq, ← pow_mul L, pow_succ x d]
  rw [hP,hK] at hU
  rw [hP]
  linear_combination -A*x*hU

theorem theta_section {S : Type*} [CommRing S] (φ : R →+* S)
    {P K H w y A x L U : R} {p q d : ℕ} (hP : P=A*x)
    (hK : K=1+w*y*x^d) (hH : H=K-1-w*y*P^d) (hL : H ∣ L-1)
    (hU : K*L^(p*q)-1=P^d*U) (hA : φ A=1) (hx : IsLeftRegular (φ x)) :
    φ P=φ x ∧ φ L=1 ∧ φ U=φ (w*y) := by
  have hp : φ P=φ x := by rw [hP,map_mul,hA,one_mul]
  have hk : φ K=1+φ (w*y)*φ x^d := by rw [hK,map_add,map_one,map_mul,map_pow]
  have hh : φ H=0 := by rw [hH,map_sub,map_sub,hk,map_one,map_mul φ (w*y) _,map_pow,hp]; ring
  obtain ⟨a,ha⟩ := hL
  have hl := congrArg φ ha
  rw [map_sub,map_one,map_mul,hh,zero_mul,sub_eq_zero] at hl
  have hu := congrArg φ hU
  rw [map_sub,map_mul,map_pow,hk,hl,one_pow,mul_one,map_one,map_mul φ (P^d) _,map_pow,hp] at hu
  refine ⟨hp,hl,hx.pow d ?_⟩
  linear_combination -hu

abbrev Poly (σ K : Type*) [CommRing K] := MvPolynomial σ K

variable {σ K : Type*} [CommRing K]

def Section (f : Poly σ K) :=
  let π := Ideal.Quotient.mk (Ideal.span {f})
  ∃ S : (Poly σ K ⧸ Ideal.span {f}) →+* Poly σ K,
    Function.RightInverse S π ∧ ∀ k, S (π (C k)) = C k

theorem iterate {u f : Poly σ K} (J : Poly σ K →+* Poly σ K)
    (hj : ∀ k, J (C k)=C k) (hu : J u=u)
    (hq : ∀ a, f ∣ J a-a) (hf : u*f ∣ J f) (e : ℕ) :
    ∃ D : Poly σ K →+* Poly σ K, (∀ k, D (C k)=C k) ∧ D u=u ∧
      (∀ a, f ∣ D a-a) ∧ (u^e*f ∣ D f) := by
  induction e with
  | zero =>
    exact ⟨RingHom.id _,fun _ => rfl,rfl,fun _ => by simp,by simp⟩
  | succ e ih =>
    obtain ⟨D,h₁,h₂,h₃,h₄⟩ := ih
    refine ⟨D.comp J,fun k => by rw [RingHom.comp_apply,hj,h₁],
      by rw [RingHom.comp_apply,hu,h₂],fun a => ?_,?_⟩
    · have h := dvd_add (h₃ (J a)) (hq a)
      rw [sub_add_sub_cancel] at h
      exact h
    · have h := map_dvd D hf
      rw [map_mul,h₂] at h
      rw [pow_succ',mul_assoc]
      exact dvd_trans (mul_dvd_mul_left u h₄) h

abbrev inc (u : Poly σ K) := algebraMap (Poly σ K) (Localization.Away u)

/-- Find a common exponent for a tuple after localization. -/
theorem common_power [Finite σ] {u f : Poly σ K}
    (R : Poly σ K →+* Localization.Away u)
    (hr : ∀ j, inc u f ∣ R (X j)-inc u (X j)) :
    ∃ e : ℕ, ∀ j, ∃ b, inc u u ^ e * (R (X j)-inc u (X j)) = inc u (f*b) := by
  choose v hv using hr
  choose d a ha using (fun j => IsLocalization.Away.surj u (v j))
  obtain ⟨n,hn⟩ := (Set.finite_range d).bddAbove
  refine ⟨n,fun j => ?_⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hn (Set.mem_range_self j))
  refine ⟨a j*u^k,?_⟩
  have hj : v j * inc u u ^ d j=inc u (a j) := ha j
  rw [hk,pow_add,hv,map_mul,map_mul,map_pow,← hj]
  ring

/-- Descent gives a genuine section of the quotient map, preserving constants. -/
theorem descend [Finite σ] {u f : Poly σ K} (hu : IsLeftRegular u)
    (J : Poly σ K →+* Poly σ K)
    (hj : ∀ k, J (C k)=C k) (hju : J u=u)
    (hq : ∀ a, f ∣ J a-a) (hf : u*f ∣ J f)
    (R : Poly σ K →+* Localization.Away u)
    (hc : ∀ k, R (C k)=inc u (C k)) (hr : R f=0)
    (hR : ∀ j, inc u f ∣ R (X j)-inc u (X j)) :
    Section f := by
  obtain ⟨e,he⟩ := common_power R hR
  choose b hb using he
  obtain ⟨D,h₁,h₂,h₃,h₄⟩ := iterate J hj hju hq hf e
  obtain ⟨s,hs⟩ := h₄
  let T := eval₂Hom C (fun j => D (X j)+f*s*D (b j))
  have hi : IsUnit (inc u u) := IsLocalization.Away.algebraMap_isUnit _
  have hdu : IsUnit (((inc u).comp D) u) := by rw [RingHom.comp_apply,h₂]; exact hi
  let D' : Localization.Away u →+* Localization.Away u :=
    IsLocalization.Away.lift u hdu
  have hd (a) : D' (inc u a) = inc u (D a) := IsLocalization.Away.lift_eq _ _ _
  have heq : D'.comp R = (inc u).comp T := by
    apply MvPolynomial.ringHom_ext
    · intro k
      rw [RingHom.comp_apply,hc,hd,h₁,RingHom.comp_apply,eval₂Hom_C]
    · intro j
      rw [RingHom.comp_apply,RingHom.comp_apply,eval₂Hom_X']
      have h := congrArg D' (hb j)
      rw [map_mul,map_pow,hd,h₂,map_sub,hd,hd,map_mul D,hs] at h
      apply (hi.pow e).mul_left_cancel
      simp only [map_add,map_mul,map_pow] at h ⊢
      linear_combination h
  have hT : T f = 0 := by
    have hh : inc u (T f) = inc u 0 := by
      change ((inc u).comp T) f = _
      rw [← heq,RingHom.comp_apply,hr,map_zero,map_zero]
    obtain ⟨⟨_,n,rfl⟩,hh'⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers u) _).mp hh
    exact hu.pow n hh'
  let I := Ideal.span {f}
  let π := Ideal.Quotient.mk I
  have hh : π.comp T = π := by
    apply MvPolynomial.ringHom_ext
    · intro k; rw [RingHom.comp_apply,eval₂Hom_C]
    · intro j
      rw [RingHom.comp_apply,eval₂Hom_X']
      apply Ideal.Quotient.eq.mpr
      apply Ideal.mem_span_singleton.mpr
      rw [add_sub_right_comm]
      exact dvd_add (h₃ _) ((dvd_mul_right f s).mul_right _)
  let S := Ideal.Quotient.lift I T (by
    intro a ha
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul,hT,zero_mul])
  refine ⟨S,?_,fun k => eval₂Hom_C _ _ k⟩
  intro a
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun hh b

/-- Specialization to x+u*x^d+z^p+t^q. -/
theorem four [IsDomain K] (p q d : ℕ) :
    let x := (X 0 : Poly (Fin 4) K)
    let u := (X 1 : Poly (Fin 4) K)
    let f := x + u*x^d + X 2 ^ p + X 3 ^ q
    ∀ R : Poly (Fin 4) K →+* Localization.Away u,
      (∀ k, R (C k)=inc u (C k)) → R f=0 →
      (∀ j, inc u f ∣ R (X j)-inc u (X j)) → Section f := by
  intro x u f R hc hr hR
  let J := eval₂Hom C (fun j : Fin 4 => if j=0 then x-f else X j)
  have hj (k) : J (C k) = C k := eval₂Hom_C _ _ _
  have hx : J x=x-f := by simp [J,x]
  have hu : J u=u := by simp [J,u]
  have hz : J (X 2)=X 2 := by simp [J]
  have ht : J (X 3)=X 3 := by simp [J]
  have hq : ∀ a, f ∣ J a-a := by
    let π := Ideal.Quotient.mk (Ideal.span {f})
    have hh : π.comp J = π := by
      apply MvPolynomial.ringHom_ext
      · intro k; rw [RingHom.comp_apply,hj]
      · intro j
        rw [RingHom.comp_apply]
        fin_cases j
        · change π (J x)=π x
          rw [hx,map_sub,show π f=0 from Ideal.Quotient.eq_zero_iff_mem.mpr
            (Ideal.mem_span_singleton.mpr (dvd_refl _)),sub_zero]
        · exact congrArg π hu
        · exact congrArg π hz
        · exact congrArg π ht
    exact fun a => Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (DFunLike.congr_fun hh a))
  have hf : u*f ∣ J f := by
    have he : J f=u*((x-f)^d-x^d) := by
      change J (x+u*x^d+X 2 ^ p+X 3 ^ q)=_
      simp only [map_add,map_mul,map_pow,hx,hu,hz,ht]
      dsimp only [f]
      ring
    rw [he]
    exact mul_dvd_mul_left u (dvd_trans (by rw [sub_right_comm,sub_self,zero_sub];simp)
      (sub_dvd_pow_sub_pow (x-f) x d))
  exact descend (isRegular_iff_ne_zero.mpr (X_ne_zero 1)).left J hj hu hq hf R hc hr hR

end
end ComplexityTwo.Retract
