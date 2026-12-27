module

public import ComplexityTwo.Power
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
Comparison of the two rows in §6. Positive exponent arithmetic is
used for the parity check. No commutativity of the quotient group is needed.
-/
@[expose] public section

namespace ComplexityTwo.Rows
noncomputable section

variable {A B Q : Type*} [CommRing A] [CommRing B] [Group Q]
variable {p q i j : ℕ}

theorem parity (h : q*i = p*j + 1) : Even ((p+q+1) * (i+j+1)) := by
  by_cases hp : Even (p+q+1)
  · exact hp.mul_right _
  apply Even.mul_left
  have hh := congrArg (fun n => n % 2) h
  change q*i%2 = (p*j+1)%2 at hh
  rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod p] at hh
  rw [Nat.even_iff, Nat.add_mod, Nat.add_mod p] at hp
  rw [Nat.even_iff, Nat.add_mod, Nat.add_mod i]
  rcases Nat.mod_two_eq_zero_or_one p with h₁ | h₁ <;>
    rcases Nat.mod_two_eq_zero_or_one q with h₂ | h₂ <;>
    rcases Nat.mod_two_eq_zero_or_one i with h₃ | h₃ <;>
    rcases Nat.mod_two_eq_zero_or_one j with h₄ | h₄ <;>
    simp [h₁,h₂,h₃,h₄] at *

theorem scalar_square (h : q*i = p*j + 1) (δ : B) :
    let r := δ ^ (i+j+1)
    let κ := r ^ q * δ ^ j
    let τ := r ^ p * δ ^ i
    ∃ k, κ * τ * δ = k ^ 2 := by
  intro r κ τ
  obtain ⟨l, hl⟩ := parity h
  refine ⟨δ ^ l, ?_⟩
  dsimp only [κ, τ, r]
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_succ, ← pow_mul]
  congr 1
  rw [show (i+j+1)*q+j+((i+j+1)*p+i)+1 = (p+q+1)*(i+j+1) by ring, hl]
  ring

theorem coprime_product {x y u : B} (hu : IsUnit u) (h : x ∣ y - u) :
    IsCoprime x y := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨w, hw⟩ := h
  refine ⟨-w*v, v, ?_⟩
  linear_combination v * hw + hv

theorem invert_square (r : SL B →* Q) (e : Elementary r)
    {I : B} (hI : I ^ 2 = -1) {x y z u : B} (hu : IsUnit u)
    (h : y ∣ x*z - u^2) : row r z y = (row r x y)⁻¹ := by
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have hc := (coprime_product (hu.pow 2) h).of_mul_right_right.symm
  have hd : y ∣ x*(z*v^2) - 1 := by
    obtain ⟨a, ha⟩ := h
    refine ⟨a*v^2, ?_⟩
    linear_combination v^2 * ha + (u*v+1) * hv
  rw [← square_left _ e hc ((mul_comm v u).trans hv)]
  exact invert_left r e hI hd

theorem invert_second_square (r : SL B →* Q) (e : Elementary r)
    {I : B} (hI : I ^ 2 = -1) {x y z u : B} (hu : IsUnit u)
    (h : x ∣ y*z - u^2) : row r x z = (row r x y)⁻¹ := by
  have hc := coprime_product (hu.pow 2) h
  rw [row_swap _ e hc.of_mul_right_right.symm hI,
      row_swap _ e hc.of_mul_right_left.symm hI]
  exact invert_square r e hI hu h

theorem equal_powers {g h : Q} (hij : q*i = p*j + 1)
    (hp : g ^ p = h ^ p) (hq : g ^ q = h ^ q) : g = h := by
  have h₁ := congrArg (fun x => x ^ i) hq
  have h₂ := congrArg (fun x => x ^ j) hp
  simp only [← pow_mul, hij, pow_succ] at h₁
  simp only [← pow_mul] at h₂
  rw [h₂] at h₁
  exact mul_left_cancel h₁

variable (f : A →+* B) [IsDomain A] [Nontrivial B]

theorem compare_rows (hf : Function.Surjective f) {I : A} (hI : I ^ 2 = -1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hij : q*i = p*j + 1)
    {a z t U ρ κ τ δ L l k : B}
    (hκ : κ*ρ = 1) (hτ : IsUnit τ) (hδ : IsUnit δ) (hL : IsUnit L)
    (hl : L = l^2) (hk : κ*τ*δ = k^2)
    (h₁ : U ∣ a^q - κ*z) (h₂ : U ∣ t*a^p - τ)
    (h₃ : z ∣ U*L - t^q) (h₄ : t ∣ U*z^p + δ*L)
    (hc : IsCoprime z t) :
    row (projection f) a (ρ*U) = row (projection f) z t := by
  let r := projection f
  have e := projection_elementary f hf
  have hI' : f I ^ 2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have hρ := isUnit_iff_exists_inv.mpr ⟨κ, (mul_comm ρ κ).trans hκ⟩
  have hk' : IsUnit κ := isUnit_iff_exists_inv.mpr ⟨ρ, hκ⟩
  have h₁' : ρ*U ∣ a^q - κ*z := by
    obtain ⟨b, hb⟩ := h₁
    exact ⟨κ*b, by linear_combination hb - U*b*hκ⟩
  have h₂' : ρ*U ∣ t*a^p - τ := by
    obtain ⟨b, hb⟩ := h₂
    exact ⟨κ*b, by linear_combination hb - U*b*hκ⟩
  have ha : IsCoprime a (ρ*U) := by
    have hh := (coprime_product hτ h₂').of_mul_right_right
    cases p with
    | zero => contradiction
    | succ p => rw [pow_succ] at hh; exact hh.of_mul_right_right.symm
  have hzu : IsCoprime z U := by
    obtain ⟨w, hw⟩ := h₃
    have hu := (show IsCoprime z (t ^ q) from hc.pow_right).add_mul_left_right w
    rw [← add_comm, ← sub_eq_iff_eq_add.mp hw] at hu
    exact hu.of_mul_right_left
  apply equal_powers hij
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hτ
    have he : ρ*U ∣ (t*v)*a^p - 1 := by
      obtain ⟨b, hb⟩ := h₂'
      exact ⟨b*v, by linear_combination v * hb + hv⟩
    have hu : IsUnit (f I * ρ * k * l) := by
      have huI : IsUnit (f I) := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
        (by rw [hI']; exact isUnit_one.neg)
      have hul : IsUnit l := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hl ▸ hL)
      have huk : IsUnit k := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp
        (by rw [← hk]; exact (hk'.mul hτ).mul hδ)
      exact ((huI.mul hρ).mul huk).mul hul
    have hd : t*v ∣ (ρ*U)*(z^p*τ) - (f I * ρ * k * l)^2 := by
      obtain ⟨b, hb⟩ := h₄
      refine ⟨b*ρ*τ^2, ?_⟩
      rw [mul_pow, mul_pow, mul_pow, hI', ← hk, ← hl]
      linear_combination ρ*τ*hb + ρ*τ*δ*L*hκ - t*b*ρ*τ*hv
    have hh := invert_second_square _ e hI' hu hd
    have heq := invert_left _ e hI' he
    have hs := row_diag _ e (show IsCoprime t (z^p) from hc.symm.pow_right)
      ((mul_comm v τ).trans hv)
    cases p with
    | zero => contradiction
    | succ p =>
      rw [← power_left _ hf hI ha, ← power_left _ hf hI hc, heq, ← hh, hs,
        row_swap _ e hc.pow_left hI']
  · have hl' : IsUnit l := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp (hl ▸ hL)
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hl'
    have h₁'' : ρ*U ∣ a^q - z*κ := by rw [mul_comm z]; exact h₁'
    have hab : IsCoprime (z*κ) (ρ*U) := by
      have u₁ : IsCoprime z ρ := ⟨0,κ, by simpa using hκ⟩
      have u₂ : IsCoprime κ (ρ*U) := ⟨ρ,0, by simpa [mul_comm] using hκ⟩
      exact (u₁.mul_right hzu).mul_left u₂
    have hq' := change_left _ e hab h₁''
    rw [mul_comm ρ U, row_diag _ e hzu hκ] at hq'
    have he := change_right _ e (show IsCoprime z (t^q) from hc.pow_right) h₃
    rw [hl, square_right _ e hzu hv] at he
    cases q with
    | zero => contradiction
    | succ q =>
      rw [← power_left _ hf hI ha, ← power_right _ hf hI hc, mul_comm ρ U, hq', he]

end
end ComplexityTwo.Rows
