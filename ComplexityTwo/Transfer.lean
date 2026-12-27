module

public import ComplexityTwo.Bezout
public import ComplexityTwo.Retract
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
The transfer in §§18–19, conditional on the indicated stable
polynomial isomorphism, coefficient assumptions, and the Bézout relation.
-/
@[expose] public section

namespace ComplexityTwo.Retract
noncomputable section
open MvPolynomial

variable {K σ τ ι : Type*} [CommRing K]

/-- From a stable polynomial isomorphism to a section of the *given* quotient. -/
theorem stable_section (g : Poly σ K)
    (e : MvPolynomial ι (Poly σ K ⧸ Ideal.span {g}) ≃+* Poly τ K)
    (he : ∀ a : K, e (C (Ideal.Quotient.mk _ (C a))) = C a) : Section g := by
  let I := Ideal.span {g}
  let π := Ideal.Quotient.mk I
  let U := e.toRingHom.comp C
  let V := (eval 0).comp e.symm.toRingHom
  have hc (a : K) : V (C a) = π (C a) := by
    change eval 0 (e.symm (C a)) = _
    rw [← he,e.symm_apply_apply,eval_C]
  choose b hb using (fun j => (show Function.Surjective π from
    Ideal.Quotient.mk_surjective) (V (X j)))
  let W := eval₂Hom C b
  have hw : π.comp W = V := by
    apply MvPolynomial.ringHom_ext
    · intro a; rw [RingHom.comp_apply,eval₂Hom_C,hc]
    · intro j; rw [RingHom.comp_apply,eval₂Hom_X',hb]
  refine ⟨W.comp U,?_,?_⟩
  · intro a
    change (π.comp W) (U a) = a
    rw [hw]
    change eval 0 (e.symm (e (C a))) = a
    rw [e.symm_apply_apply,eval_C]
  · intro a
    change W (e (C (π (C a)))) = C a
    rw [he,eval₂Hom_C]

/-- Explicit exponents. Set k=p a−2 and r=k²+3k+1, so that r+1
is divisible by p and r−1 is divisible by q. -/
theorem powers {p q a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : q*b=p*a+1) :
    ∃ m n l j h₁ h₂ : ℕ,
      p*l=m+1 ∧ p*j=n ∧ q*h₁=m ∧ q*h₂=n+1 ∧
      p*a*m=q*b*n ∧ p*a*l=q*b*j+a ∧ q*b*h₂=p*a*h₁+b := by
  have hb : b ≠ 0 := by intro hb; rw [hb,mul_zero] at h; omega
  have ha : a ≠ 0 := by
    intro ha
    rw [ha,mul_zero,zero_add] at h
    have := Nat.le_mul_of_pos_right q (Nat.pos_of_ne_zero hb)
    omega
  have hh : 2 ≤ p*a := le_trans hp (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero ha))
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hh
  have he : q*b=2+k+1 := by rw [h,hk]
  let r := k^2+3*k+1
  refine ⟨r*(q*b),r*(p*a),a*(r+k+1),a*r,b*r,b*(k+1)^2,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [← mul_assoc,hk,he]
    dsimp only [r]; ring
  · ring
  · ring
  · rw [← mul_assoc,he,hk]
    dsimp only [r]; ring
  · ring
  · rw [he,hk]
    dsimp only [r]; ring
  · rw [he,hk]
    dsimp only [r]; ring

/-- Coordinatewise consequences of p a m = q b n and its two shifts. -/
theorem unit_powers {u v : K} (hu : u*v=1)
    {p a q b m n l j h₁ h₂ : ℕ}
    (hA : p*a*m=q*b*n) (hB : p*a*l=q*b*j+a) (hC : q*b*h₂=p*a*h₁+b) :
    let y := v^(p*a)
    let w := u^(q*b)
    y^m*w^n = 1 ∧ (y^l*w^j)*u^a = 1 ∧ (y^h₁*w^h₂)*v^b=1 := by
  intro y w
  have hv := (mul_comm v u).trans hu
  dsimp only [y,w]
  constructor
  · rw [← pow_mul,← pow_mul,hA,← mul_pow,hv,one_pow]
  constructor
  · rw [← pow_mul,← pow_mul,hB,mul_assoc,← pow_add,← mul_pow,hv,one_pow]
  · rw [← pow_mul,← pow_mul,hC,mul_right_comm,← pow_add,← mul_pow,hv,one_pow]

abbrev S (K : Type*) [CommRing K] := Poly (Fin 4) K
abbrev T (K : Type*) [CommRing K] := Poly (Fin 5) K

def f (K : Type*) [CommRing K] (p q d : ℕ) : S K :=
  X 0 + X 1 * X 0 ^ d + X 2 ^ p + X 3 ^ q

def g (K : Type*) [CommRing K] (p q d : ℕ) : T K :=
  X 0 + X 2 * X 4 ^ q + X 1 * X 3 ^ p + X 2 * X 1 * X 0 ^ d

abbrev uvar (K : Type*) [CommRing K] := (X 1 : S K)
abbrev Local (K : Type*) [CommRing K] := Localization.Away (uvar K)

variable [IsDomain K]

/-- If Θ pulls back f to a multiple of g, and its coefficient is one
after the Laurent substitution, a section for g descends to one for f. -/
theorem compose {p q d : ℕ} (hg : Section (g K p q d))
    (φ : T K →+* Local K) (θ : S K →+* T K) (A : T K)
    (hφ : ∀ k, φ (C k)=inc (uvar K) (C k)) (hθ : ∀ k, θ (C k)=C k)
    (hι : φ.comp θ=inc (uvar K)) (hA : φ A=1)
    (hf : θ (f K p q d)=A*g K p q d) : Section (f K p q d) := by
  let δ := g K p q d
  let F := f K p q d
  let π := Ideal.Quotient.mk (Ideal.span {δ})
  obtain ⟨s,hs,hc⟩ := hg
  let R := φ.comp (s.comp (π.comp θ))
  have he (a) : φ (θ a)=inc (uvar K) a := DFunLike.congr_fun hι a
  have ht : φ δ = inc (uvar K) F := by
    have hh := he (f K p q d)
    rw [hf,map_mul,hA,one_mul] at hh
    exact hh
  apply four p q d R
  · intro k
    change φ (s (π (θ (C k)))) = _
    rw [hθ,hc,hφ]
  · change φ (s (π (θ (f K p q d)))) = _
    have hz : π (g K p q d)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (dvd_refl _))
    rw [hf,map_mul,hz,mul_zero,map_zero,map_zero]
  · intro j
    have hd : δ ∣ s (π (θ (X j)))-θ (X j) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hs _))
    have hh := map_dvd φ hd
    rw [ht,map_sub,he] at hh
    exact hh

/-- The retraction in §19 from a section for the source in Theorem 2. The exponent in this statement is d+1. -/
theorem transfer {p q a b d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (h : q*b=p*a+1)
    (hn : IsUnit ((p*q : ℕ) : K)) (hg : Section (g K p q (d+1))) :
    Section (f K p q (d+1)) := by
  obtain ⟨m,n,l,j,h₁,h₂,hl,hj,h₁',h₂',hA,hB,hC⟩ := powers hp hq h
  let x := (X 0 : T K)
  let y := (X 1 : T K)
  let w := (X 2 : T K)
  let z := (X 3 : T K)
  let t := (X 4 : T K)
  let A := y^m*w^n
  let B := y^l*w^j
  let D := y^h₁*w^h₂
  let P := A*x
  let κ := 1+w*y*x^d
  let H := w*y*x^d*(1-A^d)
  have heB : B^p=A*y := by
    dsimp only [B,A]
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm l p,hl,Nat.mul_comm j p,hj,pow_succ]
    ring
  have heC : D^q=A*w := by
    dsimp only [D,A]
    rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm h₁ q,h₁',Nat.mul_comm h₂ q,h₂',pow_succ]
    ring
  have heH : H=κ-1-w*y*P^d := by dsimp only [H,κ,P]; rw [mul_pow]; ring
  have hN : IsUnit ((p*q : ℕ) : T K) := by
    simpa only [map_natCast] using hn.map (C : K →+* T K)
  obtain ⟨L,U,hL,hU,hθ⟩ := theta (d:=d) (z:=z) (t:=t) hN heB heC
    (show P=A*x from rfl) (show κ=1+w*y*x^d from rfl) heH (power_divisor w y x m n d)
  let i := inc (uvar K)
  let u := i (uvar K)
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (show IsUnit u from
    IsLocalization.Away.algebraMap_isUnit _)
  let φ : T K →+* Local K := eval₂Hom (i.comp C)
    ![i (X 0), v^(p*a), u^(q*b), i (X 2)*u^a, i (X 3)*v^b]
  let θ : S K →+* T K := eval₂Hom C ![P,U,B*z*L^q,D*t*L^p]
  have hx : φ x=i (X 0) := eval₂Hom_X' _ _ _
  have hy : φ y=v^(p*a) := eval₂Hom_X' _ _ _
  have hw : φ w=u^(q*b) := eval₂Hom_X' _ _ _
  have hz : φ z=i (X 2)*u^a := eval₂Hom_X' _ _ _
  have ht : φ t=i (X 3)*v^b := eval₂Hom_X' _ _ _
  obtain ⟨ha',hb',hd'⟩ := unit_powers hv hA hB hC
  have hA' : φ A=1 := by
    dsimp only [A]
    rw [map_mul,map_pow,map_pow,hy,hw]
    exact ha'
  have hu' : φ (w*y)=u := by
    rw [map_mul,hw,hy,h,pow_succ,mul_right_comm,← mul_pow,hv,one_pow,one_mul]
  have hreg : IsLeftRegular (φ x) := by
    rw [hx]
    have hnz : uvar K ≠ 0 := X_ne_zero _
    have hnd := powers_le_nonZeroDivisors_of_noZeroDivisors hnz
    let : IsDomain (Local K) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hnd
    exact (isRegular_iff_ne_zero.mpr (fun he =>
      X_ne_zero 0 ((IsLocalization.to_map_eq_zero_iff (Local K) hnd).mp he))).left
  obtain ⟨hP',hL',hU'⟩ := theta_section φ (show P=A*x from rfl)
    (show κ=1+w*y*x^d from rfl) heH hL hU hA' hreg
  apply compose hg φ θ (A*L^(p*q))
  · exact fun k => eval₂Hom_C _ _ _
  · exact fun k => eval₂Hom_C _ _ _
  · apply MvPolynomial.ringHom_ext
    · intro k
      change φ (θ (C k)) = _
      rw [eval₂Hom_C,eval₂Hom_C]; rfl
    · intro r
      rw [RingHom.comp_apply,eval₂Hom_X']
      fin_cases r
      · exact hP'.trans hx
      · exact hU'.trans hu'
      · change φ (B*z*L^q)=i (X 2)
        rw [map_mul,map_pow,hL',one_pow,mul_one,map_mul,hz]
        have hh : φ B*u^a=1 := by dsimp only [B]; rw [map_mul,map_pow,map_pow,hy,hw]; exact hb'
        rw [mul_left_comm,hh,mul_one]
      · change φ (D*t*L^p)=i (X 3)
        rw [map_mul,map_pow,hL',one_pow,mul_one,map_mul,ht]
        have hh : φ D*v^b=1 := by dsimp only [D]; rw [map_mul,map_pow,map_pow,hy,hw]; exact hd'
        rw [mul_left_comm,hh,mul_one]
  · rw [map_mul,hA',map_pow,hL',one_pow,mul_one]
  · simp only [f,θ,map_add,map_mul,map_pow,eval₂Hom_X']
    exact hθ

theorem stable_implies_retract {p q a b d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (h : q*b=p*a+1) (hn : IsUnit ((p*q : ℕ) : K))
    (e : MvPolynomial ι (T K ⧸ Ideal.span {g K p q (d+1)}) ≃+* Poly τ K)
    (he : ∀ r : K, e (C (Ideal.Quotient.mk _ (C r))) = C r) :
    Section (f K p q (d+1)) :=
  transfer hp hq h hn (stable_section _ e he)

end
end ComplexityTwo.Retract

namespace ComplexityTwo.Retract
open MvPolynomial

/-- Characteristic-zero field version, including every coprime choice of p,q. -/
theorem polynomial_retract {k ι τ : Type*} [Field k] [CharZero k]
    {p q d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (e : MvPolynomial ι (T k ⧸ Ideal.span {g k p q (d+1)}) ≃+* Poly τ k)
    (he : ∀ r : k, e (C (Ideal.Quotient.mk _ (C r))) = C r) :
    Section (f k p q (d+1)) := by
  obtain ⟨i,j,_,_,hij⟩ := ComplexityTwo.bezout_indices hp hq hc
  have hn : IsUnit ((p*q : ℕ) : k) := isUnit_iff_ne_zero.mpr
    (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
  exact stable_implies_retract hp hq hij hn e he

end ComplexityTwo.Retract
