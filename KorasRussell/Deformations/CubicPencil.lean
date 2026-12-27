module

public import KorasRussell.Deformations.Classification
public import Mathlib.Algebra.DualNumber

/-!
# The pencil of cuspidal deformations 1 + a t

In the (2,3) case, the invariant for this pencil is the cube of the
coefficient. The parameter is recovered up to the action of the cube
roots of unity, unchanged by any further stabilization over the axis.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial TrivSqZeroExt DualNumber

variable {k : Type*} [Field k]

def pencil (a : k) : Trio k := 1 + C a * X 2

theorem at3_pencil {R : Type*} [CommRing R] [Algebra k R] (a : k) (x z t : R) :
    at3 (pencil a) x z t = 1 + algebraMap k R a * t := by simp [pencil,at3]

theorem pencil_criterion (a b c : k) :
    matchAt 2 3 (pencil a) (pencil b) c ↔ c^6 = 1 ∧ b*c^2 = a := by
  rw [matchAt,at3_pencil,at3_pencil,algebraMap_eq]
  change 1 + C b * (C c^2*X 1) - C c^6 * (1+C a*X 1) ∈
    (Ideal.span {X 0^1,X 1^2} : Ideal (Plane k)) ↔ _
  constructor
  · intro h
    obtain ⟨A,B,hAB⟩ := Ideal.mem_span_pair.mp h
    let π : Plane k →ₐ[k] k[ε] := aeval ![0,inr 1]
    have H := congrArg π hAB
    have H₀ : π (X 0) = 0 := aeval_X _ _
    have H₁ : π (X 1) = inr 1 := aeval_X _ _
    have HC (r : k) : π (C r) = inl r := π.commutes r
    rw [map_add,map_mul,map_mul,map_pow,map_pow,H₀,H₁,sq,inr_mul_inr,pow_one,
      mul_zero,mul_zero,add_zero,map_sub] at H
    replace H := sub_eq_zero.mp H.symm
    simp only [map_add,map_mul,map_pow,map_one,HC,H₁,inl_pow] at H
    have h₀ : c^6 = 1 := by simpa using (congrArg fst H).symm
    rw [h₀,inl_one,one_mul,inl_mul_inr,inl_mul_inr,inl_mul_inr] at H
    exact ⟨h₀,by simpa using congrArg snd H⟩
  · rintro ⟨h₀,h₁⟩
    rw [← map_pow C c 6,h₀,map_one,one_mul,← mul_assoc,← map_pow C c 2,← map_mul,h₁,sub_self]
    exact Ideal.zero_mem _

theorem pencil_classification [CharZero k] [IsAlgClosed k]
    (a b : k) (d e m : ℕ) (hd : 2 ≤ d) (he : 2 ≤ e) (hm : 0 < m) :
    (∃ φ : Stabilized 2 3 e (pencil b) m ≃ₐ[k] Stabilized 2 3 d (pencil a) m,
      φ (C (x 2 3 e (pencil b))) = C (x 2 3 d (pencil a))) ↔ a^3 = b^3 := by
  have h : originValue (pencil a) ≠ 0 := by simp [originValue,at3_pencil]
  rw [stable_classification _ _ _ _ _ _ (by decide) (by decide) (by decide) hd he h m hm]
  simp only [pencil_criterion]
  constructor
  · rintro ⟨c,-,hc,ha⟩
    rw [← ha,mul_pow,← pow_mul,show 2*3=6 from rfl,hc,mul_one]
  · intro heq
    by_cases hb : b = 0
    · have ha : a = 0 := by simpa [hb] using heq
      exact ⟨1,one_ne_zero,one_pow _,by simp [ha,hb]⟩
    obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (a/b) (by decide : 0 < 2)
    have h₀ : c^6 = 1 := by
      rw [show 6=2*3 from rfl,pow_mul,hc,div_pow,heq,div_self (pow_ne_zero _ hb)]
    exact ⟨c,fun hz => by simp [hz] at h₀,h₀,by rw [hc,mul_div_cancel₀ _ hb]⟩

end KorasRussell.Deformations
