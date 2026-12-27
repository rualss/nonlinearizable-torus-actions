module

public import KorasRussell.Cylinders.Interpolation

/-!
# Changing the modification exponent on a finite thickening

For `d ≥ 2` and `e ≤ 2d - 1` the symmetric shears exchange the two equations
modulo `x^e`. Both directions are proved over arbitrary commutative rings
containing the scalar reciprocals used in the transformation.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Cylinders

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Evaluate the equation at the auxiliary triple and a specified x. -/
def relation (p q d : ℕ) (x : R) (P : Point R) : R :=
  x + x^d * P.y + cusp p q P

theorem map_relation (f : R →+* S) (p q d : ℕ) (x : R) (P : Point R) :
    f (relation p q d x P) = relation p q d (f x) (P.map f) := by
  simp only [relation, map_add, map_mul, map_pow, map_cusp]
  rfl

variable {p q d e : ℕ} {a b u v x : R}

private theorem next (ha : 4 * (p : R) * a = 1) (hb : 4 * (q : R) * b = 1)
    (hv : v^3 = 0) (hx : v^2*x = 0) (P : Point R)
    (h : x + 2*v*x*P.y + cusp p q P = 0) :
    x + cusp p q (step a b v P) = 0 := by
  have hP : v^2 * cusp p q P = 0 := by
    linear_combination v^2 * h - (1+2*v*P.y) * hx
  rw [step_cusp ha hb hv P hP]
  linear_combination (1-2*v*P.y) * h + 4*P.y^2 * hx

private theorem prev (ha : 4 * (p : R) * a = 1) (hb : 4 * (q : R) * b = 1)
    (hv : v^3 = 0) (hx : v^2*x = 0) (P : Point R)
    (h : x + cusp p q P = 0) :
    x + 2*v*x*(step a b (-v) P).y + cusp p q (step a b (-v) P) = 0 := by
  have hP : (-v)^2 * cusp p q P = 0 := by
    linear_combination v^2 * h - hx
  rw [step_cusp ha hb (by rw [neg_pow, hv, mul_zero]) P hP]
  obtain ⟨c, hc⟩ := step_y_dvd a b (-v) P
  linear_combination (1+2*v*P.y) * h + 2*v*x * hc - 2*c * hx

private theorem parameter (hu : 2*u = 1) (hd : 2 ≤ d) (he : e + 1 ≤ 2*d) (hx : x^e = 0) :
    (u*x^(d-1))^3 = 0 ∧ (u*x^(d-1))^2*x = 0 ∧ x^d = 2*(u*x^(d-1))*x := by
  have h₃ : x^((d-1)*3) = 0 := pow_eq_zero_of_le (by omega) hx
  have h₂ : x^((d-1)*2+1) = 0 := pow_eq_zero_of_le (by omega) hx
  constructor
  · rw [mul_pow, ← pow_mul, h₃, mul_zero]
  constructor
  · rw [mul_pow, mul_assoc, ← pow_mul, ← pow_succ, h₂, mul_zero]
  · rw [← mul_assoc, hu, one_mul, ← pow_succ, Nat.sub_add_cancel (by omega)]

/-- Divisibility in the ordinary ring, in both directions. -/
theorem transition (ha : 4 * (p : R) * a = 1) (hb : 4 * (q : R) * b = 1)
    (hu : 2*u = 1) (hd : 2 ≤ d) (he : e + 1 ≤ 2*d) (x : R) (P : Point R) :
    (x^e ∣ relation p q d x P →
      x^e ∣ relation p q e x (step a b (u*x^(d-1)) P)) ∧
    (x^e ∣ relation p q e x P →
      x^e ∣ relation p q d x (step a b (-(u*x^(d-1))) P)) := by
  let f := Ideal.Quotient.mk (Ideal.span {x^e})
  have hf (r : R) : x^e ∣ r ↔ f r = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have hx : (f x)^e = 0 := by
    rw [← map_pow]
    exact (hf _).mp (dvd_refl _)
  have hu' : 2*f u = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg f hu
  obtain ⟨hv, hvx, hd'⟩ := parameter hu' hd he hx
  simp only [hf, map_relation, map_step, map_mul, map_pow, map_neg]
  simp only [relation, hx, hd', zero_mul, add_zero]
  exact ⟨next (map_weight f ha) (map_weight f hb) hv hvx _,
    prev (map_weight f ha) (map_weight f hb) hv hvx _⟩

end KorasRussell.Cylinders
