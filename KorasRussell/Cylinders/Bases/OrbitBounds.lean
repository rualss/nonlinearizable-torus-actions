module

public import KorasRussell.Cylinders.Bases.NegativeWeights
public import KorasRussell.Cylinders.Bases.InvariantLevel

/-!
# Growth along a homogeneous derivation fixing y

A nonzero such derivation must move x. Its first degree shift is then 1
modulo d, which forces both other derivatives to be divisible by x to
the power d−1. The relation turns the resulting degree bounds into a strict
inequality and a resonance between the degrees of z and t.
-/

@[expose] public section
noncomputable section

open KorasRussell.LND
open Finsupp (weight)

namespace KorasRussell.Bases

/-- Constraints on the three trajectory degrees m, n, l of x, z, t. -/
structure DegreePattern (p q d m n l : ℕ) : Prop where
  x_pos : 0 < m
  z_pos : 0 < n
  t_pos : 0 < l
  same : p*n = q*l
  growth : d*m < q*l

variable {p q d : ℕ}

section Bounds

variable {k A : Type*} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
variable {D : Derivation k A A} (hn : LocallyNilpotent D) {x y z t : A}

private theorem lower_bound {r : ℕ} (hr : 2 ≤ r) (hd : 2 ≤ d) (hdiv : x^(d-1) ∣ D z) :
    orbitDegree hn z = 0 ∨ d * orbitDegree hn x < r * orbitDegree hn z := by
  by_cases hz : D z = 0
  · exact Or.inl ((orbitDegree.eq_zero hn).mpr hz)
  right
  have h := (orbitDegree.le_of_dvd hn hdiv hz).trans_lt (orbitDegree.derivative_lt hn hz)
  rw [orbitDegree.pow] at h
  have h₁ := Nat.mul_le_mul_right (orbitDegree hn x) (show d ≤ 2*(d-1) by omega)
  rw [Nat.mul_assoc] at h₁
  exact h₁.trans_lt ((Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)).trans_le
    (Nat.mul_le_mul_right _ hr))

private theorem pattern (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hx : x ≠ 0) (hy : y ≠ 0) (h : x^d*y + (z^p+t^q) = 0)
    (hmove : D x ≠ 0) (hfix : D y = 0)
    (hz : x^(d-1) ∣ D z) (ht : x^(d-1) ∣ D t) :
    DegreePattern p q d (orbitDegree hn x) (orbitDegree hn z) (orbitDegree hn t) := by
  have hm := Nat.pos_of_ne_zero ((orbitDegree.eq_zero hn).not.mpr hmove)
  have he : orbitDegree hn (x^d*y) = d * orbitDegree hn x := by
    rw [orbitDegree.mul hn (pow_ne_zero d hx) hy, orbitDegree.pow,
      (orbitDegree.eq_zero hn).mpr hfix, add_zero]
  have h₁ := orbitDegree.triangle hn (show x^d*y + z^p + t^q = 0 by rwa [add_assoc])
  have h₂ := orbitDegree.triangle hn (show z^p + t^q + x^d*y = 0 by rwa [add_comm])
  have h₃ := orbitDegree.triangle hn (show t^q + x^d*y + z^p = 0 by
    rw [add_assoc, add_comm, add_assoc, h])
  simp only [he, orbitDegree.pow] at h₁ h₂ h₃
  have hnz := lower_bound hn hp hd hz
  have hnt := lower_bound hn hq hd ht
  have hdm := Nat.mul_pos (show 0 < d by omega) hm
  have hnz' : 0 < orbitDegree hn z := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.mul_zero] at h₁ h₃
    rcases hnt with hnt | hnt
    · rw [hnt, Nat.mul_zero] at h₁
      omega
    · omega
  have hnt' : 0 < orbitDegree hn t := by
    by_contra! hle
    rw [Nat.eq_zero_of_le_zero hle, Nat.mul_zero] at h₁ h₂
    omega
  exact ⟨hm, hnz', hnt', by omega, by omega⟩

end Bounds

private theorem residue (m : ℕ) (i : Exponent)
    (h : (i 1 : ℤ)*d - i 0 = (m : ℤ)*d + 1) : d-1 ≤ i 0 := by
  have hlt : m < i 1 := by
    by_contra! hle
    have hle' : (i 1 : ℤ)*d ≤ (m : ℤ)*d := by exact_mod_cast Nat.mul_le_mul_right d hle
    omega
  have hle : ((m : ℤ)+1)*d ≤ (i 1 : ℤ)*d := by
    exact_mod_cast Nat.mul_le_mul_right d hlt
  rw [add_mul, one_mul] at hle
  omega

variable {k : Type*} [Field k] [CharZero k]
variable {D : Derivation k (Cone k p q d) (Cone k p q d)} {s : Weight}

omit [CharZero k] in
private theorem forced_shift (h : ¬ coord k p q d 0 ∣ D (coord k p q d 0))
    (hw : HasWeight (D (coord k p q d 0)) (weights p q d 0 + s)) :
    ∃ m : ℕ, (ofLex s).1 = (m : ℤ)*d + 1 := by
  by_contra hn
  apply h
  conv => lhs; rw [← pow_one (coord k p q d 0)]
  apply hw.dvd
  intro i hi
  by_contra! hle
  have hc := congrArg (fun t : Weight => (ofLex t).1) hi
  simp only [weight_monomial, ofLex_toLex, ofLex_add, Prod.fst_add] at hc
  change (i 1 : ℤ) * d - i 0 = -1 + (ofLex s).1 at hc
  exact hn ⟨i 1, by omega⟩

omit [CharZero k] in
private theorem div_derivative (hw : ∀ i n,
    HasWeight (D^[n] (coord k p q d i)) (weights p q d i + n • s))
    (hs : ∃ m : ℕ, (ofLex s).1 = (m : ℤ)*d+1)
    (i : Fin 4) (hi : (ofLex (weights p q d i)).1 = 0) :
    coord k p q d 0 ^ (d-1) ∣ D (coord k p q d i) := by
  obtain ⟨m, hm⟩ := hs
  have hw' := hw i 1
  rw [one_smul, Function.iterate_one] at hw'
  apply hw'.dvd
  intro j hj
  apply residue m j
  have hc := congrArg (fun t : Weight => (ofLex t).1) hj
  simpa only [weight_monomial, ofLex_toLex, ofLex_add, Prod.fst_add, hi, zero_add, hm] using hc

/-- The arithmetic restrictions imposed by homogeneity and local nilpotence. -/
theorem degree_pattern (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hn : LocallyNilpotent D) (hne : ∃ i : Fin 4, D (coord k p q d i) ≠ 0)
    (hw : ∀ i n, HasWeight (D^[n] (coord k p q d i)) (weights p q d i + n • s))
    (hy : D (coord k p q d 1) = 0) :
    DegreePattern p q d (orbitDegree hn (coord k p q d 0))
      (orbitDegree hn (coord k p q d 2)) (orbitDegree hn (coord k p q d 3)) := by
  have : IsDomain (Cone k p q d) := cone_domain (by omega)
  let c := coord k p q d
  have hx : c 0 ≠ 0 := cone_generator_ne_zero hp _
  have hy' : c 1 ≠ 0 := cone_generator_ne_zero hp _
  have he : c 0 ^ d * c 1 + (c 2 ^ p + c 3 ^ q) = 0 := cone_rel
  have hmove : D (c 0) ≠ 0 := by
    intro h₀
    have hh : c 2 ^ p + c 3 ^ q = -(c 0 ^ d * c 1) := eq_neg_of_add_eq_zero_right he
    have hval : c 2 ^ p + c 3 ^ q ≠ 0 := by
      rw [hh]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hx) hy')
    have hfix : D (c 2 ^ p + c 3 ^ q) = 0 := by
      rw [hh, map_neg, D.leibniz, D.leibniz_pow, h₀, show D (c 1) = 0 from hy]
      simp
    obtain ⟨hz, ht⟩ := invariant_level hn hp hq hval hfix
    obtain ⟨i, hi⟩ := hne
    fin_cases i
    · exact hi h₀
    · exact hi hy
    · exact hi hz
    · exact hi ht
  have hshift := forced_shift (D := D) (s := s)
    (fun h => hmove (noLogDerivative D hn _ h)) (by simpa using hw 0 1)
  exact pattern hn hp hq hd hx hy' he hmove hy
    (div_derivative hw hshift _ rfl) (div_derivative hw hshift _ rfl)

end KorasRussell.Bases
