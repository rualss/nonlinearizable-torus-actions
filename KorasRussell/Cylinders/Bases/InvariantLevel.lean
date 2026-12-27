module

public import KorasRussell.Cylinders.Bases.OrbitDegree

/-!
# Rigidity of nonzero levels of a sum of powers

If the sum H is invariant, differentiating it shows that a multiple of
D z by the invariant pH is divisible by t to the power q−1. This gives
the usual degree argument in the original domain.
-/

@[expose] public section
noncomputable section

open KorasRussell.LND

namespace KorasRussell.Bases

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
variable {p q : ℕ} {D : Derivation k A A} (hn : LocallyNilpotent D) {z t : A}

private theorem lower_degree (hp : 2 ≤ p) (hq : 2 ≤ q) (h : z^p + t^q ≠ 0)
    (hi : D (z^p + t^q) = 0) (hz : D z ≠ 0) :
    orbitDegree hn t < orbitDegree hn z := by
  have : CharZero A := Algebra.charZero_of_charZero k A
  have hd : (p : A) * (z^p + t^q) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) h
  have hdiv : t ∣ ((p : A) * (z^p + t^q)) * D z := by
    have ht : t ∣ t^(q-1) := dvd_pow_self _ (by omega)
    apply ht.trans
    refine ⟨p*t*D z - q*z*D t, ?_⟩
    rw [map_add, D.leibniz_pow, D.leibniz_pow, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, nsmul_eq_mul] at hi
    have he (a : A) (n : ℕ) (h : 2 ≤ n) : a^n = a^(n-1)*a := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [he z p hp, he t q hq]
    linear_combination z * hi
  have h₀ : D ((p : A) * (z^p + t^q)) = 0 := by
    rw [D.leibniz, hi, D.map_natCast, smul_zero, smul_zero, add_zero]
  have hle := orbitDegree.le_of_dvd hn hdiv (mul_ne_zero hd hz)
  rw [orbitDegree.mul hn hd hz, (orbitDegree.eq_zero hn).mpr h₀, zero_add] at hle
  exact hle.trans_lt (orbitDegree.derivative_lt hn hz)

include hn in
/-- A locally nilpotent derivation preserving a nonzero sum of two
proper powers preserves each of its two arguments. -/
theorem invariant_level (hp : 2 ≤ p) (hq : 2 ≤ q) (h : z^p + t^q ≠ 0)
    (hi : D (z^p + t^q) = 0) : D z = 0 ∧ D t = 0 := by
  have hf : D z = 0 ↔ D t = 0 := by
    rw [map_add] at hi
    constructor
    · intro hz
      have h₁ : D (z^p) = 0 := by rw [D.leibniz_pow, hz, smul_zero, smul_zero]
      rw [h₁, zero_add] at hi
      rw [← orbitDegree.eq_zero hn, orbitDegree.pow] at hi
      exact (orbitDegree.eq_zero hn).mp ((Nat.mul_eq_zero.mp hi).resolve_left (by omega))
    · intro ht
      have h₂ : D (t^q) = 0 := by rw [D.leibniz_pow, ht, smul_zero, smul_zero]
      rw [h₂, add_zero] at hi
      rw [← orbitDegree.eq_zero hn, orbitDegree.pow] at hi
      exact (orbitDegree.eq_zero hn).mp ((Nat.mul_eq_zero.mp hi).resolve_left (by omega))
  by_cases hz : D z = 0
  · exact ⟨hz, hf.mp hz⟩
  have ht := hf.not.mp hz
  have hlt := lower_degree hn hp hq h hi hz
  rw [add_comm] at h hi
  exact False.elim (hlt.asymm (lower_degree hn hq hp h hi ht))

end KorasRussell.Bases
