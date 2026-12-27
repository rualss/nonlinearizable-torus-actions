module

public import KorasRussell.Cylinders.Linear.FibreData
public import KorasRussell.Cylinders.Bases.Coordinates
public import Mathlib.NumberTheory.FrobeniusNumber

/-!
# The gap at order one and a conductor for the cusp

Differentiation in the normalization parameter detects the gap at order
one. The two-generator Frobenius number supplies a conductor exponent.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Linear

variable {k : Type*} [Field k] {p q d : ℕ} {ε : k}
variable (hd : 0 < d) (hε : ε ^ q = -1)

private theorem partial_power (n : ℕ) (hn : 2 ≤ n) :
    X 0 ∣ pderiv 0 (X 0 ^ n : Plane k) := by
  rw [pderiv_pow, pderiv_X_self, mul_one]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

theorem special_gap (hp : 2 ≤ p) (hq : 2 ≤ q) (a : KR k p q d) (b : Plane k)
    (h : specialMap p hd hε a = X 0*b) : X 0 ∣ b := by
  have ht : X 0 ∣ pderiv 0 (specialMap p hd hε a) := by
    have hπ : Function.Surjective (KR.proj k p q d) := Ideal.Quotient.mkₐ_surjective _ _
    obtain ⟨f, rfl⟩ := hπ a
    let ψ := (specialMap p hd hε).comp (KR.proj k p q d)
    change X 0 ∣ pderiv 0 (ψ f)
    rw [chain_rule, show ψ (X 0) = 0 by simp [ψ, specialMap],
      show ψ (X 1) = X 1 by simp [ψ, specialMap],
      show ψ (X 2) = X 0^q by simp [ψ, specialMap],
      show ψ (X 3) = C ε * X 0^p by simp [ψ, specialMap],
      map_zero, pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      mul_zero, mul_zero, zero_add, zero_add, pderiv_C_mul]
    exact dvd_add (dvd_mul_of_dvd_right (partial_power _ hq) _)
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (partial_power _ hp) _) _)
  rw [h, pderiv_mul, pderiv_X_self, one_mul] at ht
  exact (dvd_add_left (dvd_mul_right _ _)).mp ht

private theorem powers_in_range (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (n : ℕ) (hn : p*q-p-q < n) :
    X 0 ^ n ∈ (specialMap p hd hε).range := by
  let ρ := specialMap p hd hε
  have hne : ε ≠ 0 := by
    intro he
    rw [he, zero_pow (show q ≠ 0 by omega)] at hε
    exact neg_ne_zero.mpr one_ne_zero hε.symm
  have hz : X 0 ^ q ∈ ρ.range := ⟨KR.z k p q d, KR.lift_z _ _ _ _ _ _ _ _ _⟩
  have ht : X 0 ^ p ∈ ρ.range := by
    refine (AlgHom.mem_range ρ).mpr ⟨algebraMap k _ ε⁻¹ * KR.t k p q d, ?_⟩
    rw [map_mul, ρ.commutes, algebraMap_eq,
      show ρ (KR.t k p q d) = C ε * X 0 ^ p by simp [ρ, specialMap],
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
  have h := (frobeniusNumber_iff.mp (frobeniusNumber_pair hc hp hq)).2 n hn
  obtain ⟨a,b,he⟩ := (AddSubmonoid.mem_closure_pair _ _ _).mp h
  rw [← he, smul_eq_mul, smul_eq_mul, pow_add, Nat.mul_comm a, Nat.mul_comm b,
    pow_mul, pow_mul]
  exact ρ.range.mul_mem (ρ.range.pow_mem ht _) (ρ.range.pow_mem hz _)

theorem conductor_power (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (n : ℕ) (hn : p*q-p-q < n) (f : Plane k) :
    X 0 ^ n * f ∈ (specialMap p hd hε).range := by
  let S := (specialMap p hd hε).range
  induction f using MvPolynomial.induction_on generalizing n with
  | C c => exact S.mul_mem (powers_in_range hd hε hp hq hc n hn) (S.algebraMap_mem c)
  | add f g hf hg =>
    rw [mul_add]
    exact S.add_mem (hf n hn) (hg n hn)
  | mul_X f i hf =>
    fin_cases i
    · change X 0 ^ n * (f * X 0) ∈ S
      rw [mul_comm f, ← mul_assoc, ← pow_succ]
      exact hf _ (by omega)
    · change X 0 ^ n * (f * X 1) ∈ S
      rw [← mul_assoc]
      exact S.mul_mem (hf n hn) ⟨KR.y k p q d, KR.lift_y _ _ _ _ _ _ _ _ _⟩

theorem special_fibre (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) :
    Exceptional (specialMap p hd hε) (KR.x k p q d) (X 0) := by
  refine ⟨special_kernel hd hε (by omega) (by omega) hc, prime_X, special_gap hd hε hp hq,
    ⟨p*q-p-q+1, fun f => conductor_power hd hε hp hq hc _ (Nat.lt_succ_self _) f⟩, ?_⟩
  intro u hu
  obtain ⟨c, _, rfl⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
  exact ⟨c, rfl⟩

end KorasRussell.Cylinders.Linear
