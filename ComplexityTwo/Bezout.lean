module

public import Mathlib.Data.Int.GCD
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ComplexityTwo

/-- Positive exponents in the order used in the monomial M=z^i t^j. -/
theorem bezout_indices {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) :
    ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ q*i=p*j+1 := by
  let a := Nat.gcdA q p
  let b := Nat.gcdB q p
  have he : (q:ℤ)*a + p*b = 1 := by
    dsimp only [a,b]
    rw [← Nat.gcd_eq_gcd_ab, hc.symm.gcd_eq_one, Nat.cast_one]
  let k := (a.natAbs : ℤ) + b.natAbs + 1
  have hk : 0 ≤ k := by dsimp only [k]; omega
  have hi : 0 < a+p*k := by
    have hh : k ≤ (p:ℤ)*k := le_mul_of_one_le_left hk (by omega)
    dsimp only [k] at *
    omega
  have hj : 0 < -b+q*k := by
    have hh : k ≤ (q:ℤ)*k := le_mul_of_one_le_left hk (by omega)
    dsimp only [k] at *
    omega
  refine ⟨(a+p*k).toNat,(-b+q*k).toNat,by omega,by omega,?_⟩
  apply Int.ofNat_injective
  change ((q * (a+p*k).toNat : ℕ) : ℤ) = ((p * (-b+q*k).toNat+1 : ℕ) : ℤ)
  rw [Int.natCast_mul,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg hi.le,
    Int.toNat_of_nonneg hj.le,Nat.cast_one]
  linear_combination he

end ComplexityTwo
