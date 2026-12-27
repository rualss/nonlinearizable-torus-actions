module

public import KorasRussell.Transport.Indicator

/-!
# The two initial errors in the output iteration

The calculation is performed in the finite algebra of integral
representatives. We test every prime over the parameter and use the
radical only to obtain orders of vanishing of actual powers.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx

variable {T Q : Type*} [CommRing T] [CommRing Q]

/-- Initial estimate for V. -/
def guess (L I : T) := I-L

/-- Multiplier of G in the correction. -/
def correction (A I r i : T) (n : ℕ) := (2*I-1)*(1+r)^(2*n)-A*i

def scaled (L I i : T) := (2*I-1)*I-L*i

def errorLinear (V A L I r i : T) (n : ℕ) :=
  1 - scaled L I i * (2*V) + correction A I r i n

theorem indicator_estimate {n : ℕ} (hn : 0 < n)
    (t V A c J r L I D i : T) (hi : 2*i = 1) (ha : t ∣ A) (hc : t ∣ c)
    (hv : V*(V-1)^2 = -(c*r)*J)
    (hl : (L-A-r)^2 = 4*A*r) (hL : L*(V^2+r) = A*V)
    (hD : (1+r)^n - (1-V^2)^n = (V^2+r)*D)
    (hI : t ∣ I - V*D*((1+r)^n+(1-V^2)^n)) :
    guess L I - V ∈ (Ideal.span {t}).radical ∧
    errorLinear V A L I r i n ∈ (Ideal.span {t}).radical := by
  have H (P : Ideal T) (hP : P.IsPrime) (ht : Ideal.Quotient.mk P t = 0) :
      Ideal.Quotient.mk P (guess L I - V) = 0 ∧
      Ideal.Quotient.mk P (errorLinear V A L I r i n) = 0 := by
    let π := Ideal.Quotient.mk P
    have hz {x : T} (h : t ∣ x) : π x = 0 := by
      obtain ⟨y, rfl⟩ := h
      rw [map_mul, show π t = 0 from ht, zero_mul]
    have h₁ := congrArg π hv
    have h₂ := congrArg π hl
    have h₃ := congrArg π hL
    have h₄ := congrArg π hD
    have h₅ := hz hI
    have h₆ := congrArg π hi
    simp only [map_mul, map_one, map_ofNat, map_neg, map_sub, map_pow, map_add, hz ha,
      hz hc, zero_mul, mul_zero, neg_zero] at h₁ h₂ h₃ h₄ h₅ h₆
    have h := indicator_residues hn (π V) (π r) (π L) (π I) (π D) (π i)
      h₆ h₁ h₂ h₃ h₄ (sub_eq_zero.mp h₅)
    change π _ = 0 ∧ π _ = 0
    simpa only [guess, errorLinear, correction, scaled, map_mul, map_ofNat, map_sub, map_add,
      map_one, map_pow, hz ha] using h
  exact ⟨radical_test (fun P hP ht => (H P hP ht).1),
    radical_test (fun P hP ht => (H P hP ht).2)⟩

/-- The two expressions used in the error recursion have integral
representatives even though the multiplier itself need not have one. -/
theorem correction_eq {G U c ci V A L I r i : Q} {n : ℕ}
    (hu : G*U = -c) (hc : c*ci=1) (hL : L = A*G) (hI : I = G*(1+r)^(2*n)) :
    let l := G*correction A I r i n*ci
    c*l = scaled L I i ∧ 1-l*(2*c*V+U) = errorLinear V A L I r i n := by
  have h : G*correction A I r i n = scaled L I i := by
    unfold correction scaled
    rw [hL, hI]
    ring
  dsimp only [errorLinear]
  constructor
  · rw [h, mul_left_comm, hc, mul_one]
  · have hs : G*correction A I r i n*ci*U = -correction A I r i n := by
      rw [mul_right_comm, mul_right_comm G _ U, hu]
      linear_combination -correction A I r i n * hc
    rw [mul_add, hs, ← h]
    linear_combination -2*G*correction A I r i n*V*hc

end KorasRussell.Stable
