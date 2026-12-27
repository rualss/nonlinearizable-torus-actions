module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Algebra
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.Ring

/-!
# Initial coefficients of an algebraic scaling

A weight bound includes the proposed coefficient at that weight. A zero
coefficient is allowed, so the rules are stable under cancellation.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- A polynomial scaling reducing to the identity at parameter one. -/
structure Scaling (k B : Type*) [CommRing k] [CommRing B] [Algebra k B] where
  map : B →ₐ[k] B[X]
  eval_one : ∀ b, eval 1 (map b) = b

namespace Scaling

variable (ρ : Scaling k B)

/-- Exact scaling by the specified exponent. -/
def Pure (b : B) (d : ℕ) : Prop := ρ.map b = X^d * C b

/-- Order at least d for the scaling of b, and coefficient a at that order. -/
def Starts (b : B) (d : ℕ) (a : B) : Prop :=
  ∃ q : B[X], ρ.map b = X^d * q ∧ eval 0 q = a

variable {ρ} {a b c t : B} {d e : ℕ}

theorem Pure.starts (h : ρ.Pure b d) : ρ.Starts b d b :=
  ⟨C b, h, eval_C⟩

theorem starts_zero (ρ : Scaling k B) (d : ℕ) : ρ.Starts 0 d 0 :=
  ⟨0, by rw [map_zero, mul_zero], eval_zero⟩

theorem starts_any (ρ : Scaling k B) (b : B) : ρ.Starts b 0 (eval 0 (ρ.map b)) :=
  ⟨_, by rw [pow_zero, one_mul], rfl⟩

theorem pure_scalar (ρ : Scaling k B) (r : k) : ρ.Pure (algebraMap k B r) 0 := by
  rw [Pure, pow_zero, one_mul, ρ.map.commutes, Polynomial.algebraMap_apply]

theorem Pure.mul (hb : ρ.Pure b d) (hc : ρ.Pure c e) : ρ.Pure (b*c) (d+e) := by
  rw [Pure, map_mul, hb, hc, map_mul, pow_add]
  ring

theorem Pure.pow (hb : ρ.Pure b d) (n : ℕ) : ρ.Pure (b^n) (d*n) := by
  rw [Pure, map_pow, hb, map_pow, pow_mul, mul_pow]

theorem Pure.sub (hb : ρ.Pure b d) (hc : ρ.Pure c d) : ρ.Pure (b-c) d := by
  rw [Pure, map_sub, hb, hc, map_sub, mul_sub]

theorem Pure.add (hb : ρ.Pure b d) (hc : ρ.Pure c d) : ρ.Pure (b+c) d := by
  rw [Pure, map_add, hb, hc, map_add, mul_add]

theorem Starts.mul (hb : ρ.Starts b d a) (hc : ρ.Starts c e t) :
    ρ.Starts (b*c) (d+e) (a*t) := by
  obtain ⟨p,hp,ha⟩ := hb
  obtain ⟨q,hq,ht⟩ := hc
  refine ⟨p*q, ?_, by rw [eval_mul, ha, ht]⟩
  rw [map_mul, hp, hq, pow_add]
  ring

theorem Starts.pow (hb : ρ.Starts b d a) (n : ℕ) : ρ.Starts (b^n) (d*n) (a^n) := by
  obtain ⟨p,hp,ha⟩ := hb
  exact ⟨p^n, by rw [map_pow, hp, pow_mul, mul_pow], by rw [eval_pow, ha]⟩

theorem Starts.add (hb : ρ.Starts b d a) (hc : ρ.Starts c d t) :
    ρ.Starts (b+c) d (a+t) := by
  obtain ⟨p,hp,ha⟩ := hb
  obtain ⟨q,hq,ht⟩ := hc
  exact ⟨p+q, by rw [map_add, hp, hq, mul_add], by rw [eval_add, ha, ht]⟩

theorem Starts.sub (hb : ρ.Starts b d a) (hc : ρ.Starts c d t) :
    ρ.Starts (b-c) d (a-t) := by
  obtain ⟨p,hp,ha⟩ := hb
  obtain ⟨q,hq,ht⟩ := hc
  exact ⟨p-q, by rw [map_sub, hp, hq, mul_sub], by rw [eval_sub, ha, ht]⟩

theorem Starts.sum {ι : Type*} (I : Finset ι) (p q : ι → B)
    (h : ∀ i ∈ I, ρ.Starts (p i) d (q i)) :
    ρ.Starts (∑ i ∈ I, p i) d (∑ i ∈ I, q i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ρ.starts_zero d
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem Starts.drop (hb : ρ.Starts b d a) (h : e < d) : ρ.Starts b e 0 := by
  obtain ⟨p,hp,_⟩ := hb
  refine ⟨X^(d-e)*p, ?_, ?_⟩
  · rw [hp, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le]
  · rw [eval_mul, eval_pow, eval_X, zero_pow (Nat.sub_pos_of_lt h).ne', zero_mul]

theorem Starts.top (hb : ρ.Starts b d a) : (ρ.map b).coeff d = a := by
  obtain ⟨p,hp,ha⟩ := hb
  rw [hp, ← zero_add d, coeff_X_pow_mul', zero_add, ite_eq_left (le_refl _), Nat.sub_self,
    coeff_zero_eq_eval_zero, ha]

theorem Starts.lower (hb : ρ.Starts b d a) (h : e < d) : (ρ.map b).coeff e = 0 :=
  (hb.drop h).top

theorem Starts.leading_eq (hb : ρ.Starts b d a) (hc : ρ.Starts b e t)
    (ha : a ≠ 0) (ht : t ≠ 0) : d = e ∧ a = t := by
  have he : d = e := by
    rcases lt_trichotomy d e with h | h | h
    · exact (ha (hb.top.symm.trans (hc.lower h))).elim
    · exact h
    · exact (ht (hc.top.symm.trans (hb.lower h))).elim
  exact ⟨he,hb.top.symm.trans (he.symm ▸ hc.top)⟩

theorem starts_of_coeff (ρ : Scaling k B) (b : B) (d : ℕ)
    (h : ∀ i < d, (ρ.map b).coeff i = 0) : ρ.Starts b d ((ρ.map b).coeff d) := by
  obtain ⟨p, hp⟩ := X_pow_dvd_iff.mpr h
  have hh : ρ.Starts b d (eval 0 p) := ⟨p,hp,rfl⟩
  rwa [hh.top]

theorem Starts.cancel [IsDomain B] [UniqueFactorizationMonoid B] (hb : ρ.Starts b d a)
    (ha : a ≠ 0) (h : ρ.Starts (b*c) (d+e) (a*t)) : ρ.Starts c e t := by
  obtain ⟨p,hp,hpa⟩ := hb
  obtain ⟨q,hq,hqa⟩ := h
  rw [map_mul, hp, pow_add, mul_assoc, mul_assoc, mul_right_inj' (pow_ne_zero d X_ne_zero)] at hq
  have hn : ¬X ∣ p := by rwa [X_dvd_iff, coeff_zero_eq_eval_zero, hpa]
  have hc := (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hn).pow_left (m := e)
  obtain ⟨r, hr⟩ := hc.dvd_of_dvd_mul_left (show X^e ∣ p * ρ.map c from ⟨_, hq⟩)
  rw [hr, mul_left_comm, mul_right_inj' (pow_ne_zero e X_ne_zero)] at hq
  rw [← hq, eval_mul, hpa, mul_right_inj' ha] at hqa
  exact ⟨r, hr, hqa⟩

theorem pure_zero (ρ : Scaling k B) (d : ℕ) : ρ.Pure 0 d := by
  rw [Pure, map_zero, map_zero, mul_zero]

theorem Pure.sum {ι : Type*} (I : Finset ι) (p : ι → B)
    (h : ∀ i ∈ I, ρ.Pure (p i) d) : ρ.Pure (∑ i ∈ I, p i) d := by
  unfold Pure at *
  rw [map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl h

/-- Every coefficient has the indicated weight. -/
def Graded (ρ : Scaling k B) : Prop := ∀ b d, ρ.Pure ((ρ.map b).coeff d) d

theorem Pure.graded (hb : ρ.Pure b d) (i : ℕ) : ρ.Pure ((ρ.map b).coeff i) i := by
  rw [hb, mul_comm, coeff_C_mul, coeff_X_pow]
  split
  · next h => rw [mul_one, h]; exact hb
  · rw [mul_zero]; exact ρ.pure_zero _

theorem graded_of_generators (ρ : Scaling k B) (s : Set B) (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ x ∈ s, ∃ d, ρ.Pure x d) : ρ.Graded := by
  intro b
  have hb : b ∈ Algebra.adjoin k s := hs.symm ▸ Algebra.mem_top
  induction hb using Algebra.adjoin_induction with
  | mem x hx => exact (h x hx).choose_spec.graded
  | algebraMap a => exact (ρ.pure_scalar a).graded
  | add x y _ _ hx hy =>
    intro d
    rw [map_add, coeff_add]
    exact (hx d).add (hy d)
  | mul x y _ _ hx hy =>
    intro d
    rw [map_mul, coeff_mul]
    apply Pure.sum
    intro i hi
    have hh := Finset.mem_antidiagonal.mp hi
    exact hh ▸ (hx i.1).mul (hy i.2)

end Scaling
end KorasRussell.Relative.Homogeneous
