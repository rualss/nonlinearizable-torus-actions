module

public import KorasRussell.Transport.Quartic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# An integral indicator on the output quotient

Let W = 1+r and D = 1−V². The factorization of W^(2n)−D^(2n)
separates the two branches with V = 1. The error containing D^(2n)
is small because X = U+cV and GU = −c. No idempotent splitting or
reduced quotient is required for the formula itself.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

variable {T Q : Type*} [CommRing T] [CommRing Q]

/-- An apparent denominator in the second summand of the indicator
is absorbed by a power of the parameter. -/
theorem clear_indicator_error (f : T →+* Q) (t c U X V J : T) (G : Q) {n : ℕ}
    (hc : t ∣ c) (hu : G*f U = -f c) (hx : X = U+c*V) (hj : X*J = (V-1)^2)
    (hg : ∃ a : T, G*f (c^n) = f (t*a)) :
    ∃ b : T, G * f ((1-V^2)^(2*n)) = f (t*b) := by
  obtain ⟨a, ha⟩ := hg
  obtain ⟨d,hd⟩ := hc
  obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow X (c*V) n
  have he : X^n = (c*V)^n + U*r := by
    rw [← sub_eq_iff_eq_add', hr, hx, add_sub_cancel_right]
  have hX : G*f (X^n) = f (t*(a*V^n-d*r)) := by
    rw [he, mul_pow, map_add, map_mul, map_mul, mul_add, ← mul_assoc, ha, ← mul_assoc,
      hu, hd]
    simp only [map_mul, map_sub]
    ring
  have hV : (1-V^2)^(2*n) = X^n * (J*(1+V)^2)^n := by
    rw [pow_mul, ← mul_pow, ← mul_assoc, hj]
    congr 1
    ring
  refine ⟨(a*V^n-d*r)*(J*(1+V)^2)^n, ?_⟩
  rw [hV, map_mul, ← mul_assoc, hX, ← map_mul, mul_assoc]

theorem make_indicator (f : T →+* Q) (t c U X V J r : T) (G : Q) {n : ℕ}
    (hc : t ∣ c) (hu : G*f U = -f c) (hx : X = U+c*V) (hj : X*J = (V-1)^2)
    (hg : ∃ a : T, G*f (c^n) = f (t*a)) (he : G*f (V^2+r) = f V) :
    ∃ I D : T, f I = G*(1+f r)^(2*n) ∧
      (1+r)^n-(1-V^2)^n = (V^2+r)*D ∧
      t ∣ I - V*D*((1+r)^n+(1-V^2)^n) := by
  obtain ⟨b,hb⟩ := clear_indicator_error f t c U X V J G hc hu hx hj hg
  have hd : (V^2+r) ∣ (1+r)^n-(1-V^2)^n := by
    obtain ⟨d,h⟩ := sub_dvd_pow_sub_pow (1+r) (1-V^2) n
    exact ⟨d, by rw [h, show 1+r-(1-V^2)=V^2+r by ring]⟩
  obtain ⟨D,hD⟩ := hd
  let W := (1+r)^n+(1-V^2)^n
  refine ⟨V*D*W + t*b,D,?_,hD,⟨b,by exact add_sub_cancel_left _ _⟩⟩
  have hw : (1+r)^(2*n) = (V^2+r)*D*W + (1-V^2)^(2*n) := by
    rw [← hD, Nat.mul_comm, pow_mul, pow_mul]
    unfold W
    ring
  rw [← map_one f, ← map_add, ← map_pow, hw, map_add, map_add, mul_add G, hb,
    map_mul f ((V^2+r)*D), map_mul f (V^2+r), map_mul f (V*D),
    map_mul f V, ← mul_assoc G, ← mul_assoc G, he]

/-- The three residue possibilities are distinguished by a polynomial
which is one on the middle branch and zero on the two others. -/
theorem indicator_residues [IsDomain T] {n : ℕ} (hn : 0 < n)
    (V r L I D i : T) (hi : 2*i = 1) (hv : V*(V-1)^2 = 0)
    (hl : (L-0-r)^2 = 0) (hL : L*(V^2+r) = 0)
    (hD : (1+r)^n - (1-V^2)^n = (V^2+r)*D)
    (hI : I = V*D*((1+r)^n+(1-V^2)^n)) :
    I-L-V = 0 ∧
      1-((2*I-1)*I-L*i)*(2*V) + ((2*I-1)*(1+r)^(2*n)-0*i) = 0 := by
  have h : L = r := by simpa [sub_eq_zero] using hl
  subst L
  rcases mul_eq_zero.mp hv with h | h
  · subst V
    have hr : r = 0 := by simpa [← sq] using hL
    subst r
    simp [hI]
  · have hv' : V = 1 := by simpa [sub_eq_zero] using h
    subst V
    rcases mul_eq_zero.mp hL with hr | hr
    · subst r
      simp [zero_pow hn.ne'] at hD
      have hd : D = 1 := hD.symm
      subst D
      simp [hI, zero_pow hn.ne']
      ring
    · have h' : 1+r = 0 := by simpa using hr
      have hr' : r = -1 := eq_neg_of_add_eq_zero_right h'
      subst r
      simp [hI, zero_pow hn.ne', zero_pow (show 2*n ≠ 0 by omega)]
      linear_combination -hi

end KorasRussell.Stable
