module

public import KorasRussell.Deformations.Basic
public import KorasRussell.Deformations.Normalization
public import KorasRussell.Cylinders.Linear.SpecialFibre
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # The common exceptional fibre after arbitrary stabilization -/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial
open KorasRussell.Cylinders

variable {k : Type*} [Field k] {p q d : ℕ} (Q : Trio k) {ε : k}
  (hd : 0 < d) (hε : ε ^ q = -1)

def special (p : ℕ) (Q : Trio k) (hd : 0 < d) (hε : ε ^ q = -1) :
    Base p q d Q →ₐ[k] Plane k :=
  lift p q d Q 0 (X 1) (X 0^q) (C ε * X 0^p) (by
    rw [form,zero_pow hd.ne',zero_mul,zero_mul,add_zero,add_zero,
      mul_pow,← map_pow,hε,map_neg,map_one,← pow_mul,← pow_mul,Nat.mul_comm q p]
    ring)

theorem special_compare (f : Ambient k) :
    special p Q hd hε (proj p q d Q f) =
    Linear.specialMap p hd hε (KR.proj k p q d f) := rfl

theorem special_kernel (hp : 0 < p) (hq : 0 < q) (hc : Nat.Coprime p q)
    (u : Base p q d Q) : special p Q hd hε u = 0 ↔ x p q d Q ∣ u := by
  constructor
  · obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {equation p q d Q}) u
    change special p Q hd hε (proj p q d Q f) = 0 → x p q d Q ∣ proj p q d Q f
    rw [special_compare,Linear.special_kernel hd hε hp hq hc]
    rintro ⟨b,hb⟩
    obtain ⟨g,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {KorasRussell.equation k p q d}) b
    change KR.proj k p q d f = KR.proj k p q d (X 0) * KR.proj k p q d g at hb
    rw [← map_mul] at hb
    obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hb)
    have hh := relation p q d Q
    have hu : proj p q d Q (KorasRussell.equation k p q d) =
        x p q d Q * (1-at3 Q (x p q d Q) (z p q d Q) (t p q d Q)) := by
      unfold x y z t at *
      rw [KorasRussell.equation,map_add,map_add,map_add,map_pow,map_pow,map_mul,map_pow]
      unfold form at hh
      linear_combination hh
    refine ⟨proj p q d Q g + (1-at3 Q (x p q d Q) (z p q d Q) (t p q d Q)) * proj p q d Q v,?_⟩
    have H := congrArg (proj p q d Q) hv
    rw [map_sub,map_mul,map_mul,hu] at H
    unfold x at *
    linear_combination H
  · rintro ⟨v,rfl⟩
    rw [map_mul,special,lift_x,zero_mul]

theorem exceptional (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) :
    Linear.Exceptional (special p Q hd hε) (x p q d Q) (X 0) := by
  have H := Linear.special_fibre hd hε hp hq hc
  refine ⟨special_kernel Q hd hε (by omega) (by omega) hc,H.prime,?_,?_,H.units⟩
  · intro a b hab
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {equation p q d Q}) a
    exact H.gap (KR.proj k p q d f) b hab
  · obtain ⟨n,hn⟩ := H.conductor
    refine ⟨n, fun b => ?_⟩
    obtain ⟨a,ha⟩ := hn b
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {KorasRussell.equation k p q d}) a
    exact ⟨proj p q d Q f,ha⟩

theorem extend_exceptional {A : Type*} [CommRing A] [Algebra k A]
    {ρ : A →ₐ[k] Plane k} {a : A} {l : Plane k} (H : Linear.Exceptional ρ a l)
    (m : ℕ) :
    Linear.Exceptional (mapAlgHom (σ := Fin m) ρ) (C a) (C l) := by
  refine ⟨fun f => (C_dvd_iff_map_hom_eq_zero ρ.toRingHom a H.kernel f).symm,
    by rw [prime_C_iff]; exact H.prime,?_,?_,?_⟩
  · intro f g he
    rw [C_dvd_iff_dvd_coeff]
    intro i
    apply H.gap (f.coeff i)
    rw [mapAlgHom_apply] at he
    simpa only [coeff_map,coeff_C_mul,AlgHom.coe_toRingHom]
      using congrArg (fun w : MvPolynomial (Fin m) (Plane k) => w.coeff i) he
  · obtain ⟨n,hn⟩ := H.conductor
    refine ⟨n,fun u => ?_⟩
    induction u using MvPolynomial.induction_on with
    | C c =>
      obtain ⟨v,hv⟩ := hn c
      refine ⟨C v,?_⟩
      simp [hv]
    | add f g hf hg =>
      obtain ⟨a,ha⟩ := hf
      obtain ⟨b,hb⟩ := hg
      exact ⟨a+b,by rw [map_add,ha,hb,mul_add]⟩
    | mul_X f i hf =>
      obtain ⟨a,ha⟩ := hf
      exact ⟨a * X i,by rw [map_mul,ha,mul_assoc]; simp⟩
  · intro u hu
    obtain ⟨v,hv,rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    obtain ⟨c,rfl⟩ := H.units v hv
    exact ⟨c,rfl⟩

end KorasRussell.Deformations
