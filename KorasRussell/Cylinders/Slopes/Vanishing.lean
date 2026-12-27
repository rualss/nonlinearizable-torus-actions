module

public import KorasRussell.Cylinders.Slopes.Strict
public import KorasRussell.Cylinders.Coordinates.Leading

/-!
# Vanishing of an affine slope along the singular line

A nonzero slope on that line can be inverted to arbitrary prescribed
weight by a finite geometric sum. Translating the original free variable
then produces a coordinate whose leading form depends on that variable.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Bases

namespace KorasRussell

universe u

namespace Cylinders.Slopes

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {p q d N : ℕ}

theorem shift_coordinate (φ : A[X] ≃ₐ[k] MvPolynomial (Fin 4) k) {a b : A}
    (h : φ (C b + X * C a) = MvPolynomial.X 0) (r : A) :
    ∃ ψ : A[X] ≃ₐ[k] MvPolynomial (Fin 4) k,
      ψ (C (b+a*r) + X*C a) = MvPolynomial.X 0 := by
  let e := (taylorEquiv r).restrictScalars k
  refine ⟨e.symm.trans φ,?_⟩
  rw [AlgEquiv.trans_apply,← h,φ.injective.eq_iff,AlgEquiv.symm_apply_eq,map_add e,map_mul e]
  change C (b+a*r) + X*C a = taylor r (C b) + taylor r X * taylor r (C a)
  rw [map_add,map_mul,taylor_C,taylor_C,taylor_X]
  ring

theorem shift_power (a b t : A) (n : ℕ) : ∃ r, b * (1-a*t)^n = b+a*r := by
  have hd : a ∣ (1-a*t)^n - 1 := by
    have hh := sub_dvd_pow_sub_pow (1-a*t) 1 n
    rw [one_pow,sub_right_comm,sub_self,zero_sub] at hh
    exact (dvd_neg.mpr (dvd_mul_right _ _)).trans hh
  obtain ⟨h,hh⟩ := hd
  exact ⟨b*h, by linear_combination b*hh⟩

theorem lowered_constant {a : KR k p q d} (b : KR k p q d) {c : k} (hc : c ≠ 0)
    {v : target k p q d} (h : Form N 1 low (C a - algebraMap k (source k p q d) c) v) :
    ∃ r, Form N 1 0 (C (b+a*r)) 0 := by
  let t := algebraMap k (KR k p q d) c⁻¹
  have ht := h.neg.mul (Form.scalar c⁻¹)
  have he : -(C a - algebraMap k (source k p q d) c) *
      algebraMap k (source k p q d) c⁻¹ = C (1-a*t) := by
    rw [neg_sub,sub_mul,← map_mul,mul_inv_cancel₀ hc,map_one,map_sub,map_one,map_mul]
    rfl
  rw [add_zero,he] at ht
  obtain ⟨n,hn⟩ := ht.lower (C b)
  obtain ⟨r,hr⟩ := shift_power a b t n
  rw [← map_pow,← map_mul,hr] at hn
  exact ⟨r,hn⟩

variable [CharZero k]

theorem slope_in_base (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {a b : KR k p q d} (ha : a ≠ 0)
    (φ : source k p q d ≃ₐ[k] MvPolynomial (Fin 4) k)
    (h : φ (C b + X*C a) = MvPolynomial.X 0) :
    a ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} := by
  have : IsDomain (KR k p q d) := base_domain (by omega) (by omega)
  obtain ⟨D,hne,hn,he⟩ := coordinateLeading k (KR k p q d) φ _ h
  have hu : (C b + X*C a).leadingCoeff = a := by
    rw [add_comm,mul_comm (X : Polynomial (KR k p q d)) (C a)]
    exact Separated.leading_form monic_X (by simp) ha
  rw [hu] at he
  exact (invariant_of_nonzero hp hq hc hd hne hn he).mem_adjoin

end Cylinders.Slopes

open Cylinders.Slopes

/-- An affine expression which is a coordinate of the cylinder must
have zero slope everywhere over the singular point of the cusp. -/
theorem coordinateSlopeVanishes (k : Type u) [Field k] [CharZero k]
    (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (b a : KR k p q d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k)
    (he : φ (C b + X*C a) = MvPolynomial.X 0)
    (ε : KR k p q d →ₐ[k] k) (hx : ε (KR.x k p q d) = 0)
    (hz : ε (KR.z k p q d) = 0) (ht : ε (KR.t k p q d) = 0) : ε a = 0 := by
  by_contra hn
  have : IsDomain (Cone k p q d) := cone_domain (by omega)
  have ha : a ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hb := slope_in_base hp hq hc hd ha φ he
  let N := p*q+1
  obtain ⟨v,hv⟩ := base_strict hp hq (by unfold N; omega : 0 < N) ε hx hz ht hb
  obtain ⟨r,hr⟩ := lowered_constant b hn hv
  obtain ⟨ψ,hψ⟩ := shift_coordinate φ he r
  have h₀ := (hv.weaken low_neg).add (Form.scalar (ε a))
  rw [sub_add_cancel,zero_add] at h₀
  have h₁ := Form.variable_s.mul h₀
  rw [add_zero] at h₁
  have h₂ := hr.add h₁
  rw [zero_add] at h₂
  have hdeg := initial_coordinate hp hq hc hd (by unfold N; simp) ψ hψ h₂
  rw [Polynomial.algebraMap_apply,mul_comm (X : Polynomial (Cone k p q d)) (C _),natDegree_C_mul_X _
    ((_root_.map_ne_zero _).mpr hn)] at hdeg
  exact one_ne_zero hdeg

end KorasRussell
