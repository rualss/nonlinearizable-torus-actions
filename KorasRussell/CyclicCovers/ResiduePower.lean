module

public import KorasRussell.CyclicCovers.Contact
public import KorasRussell.CyclicCovers.LinearBranch

/-!
# Ruling out a pure power on a vertical divisor

The argument is local in the coefficient ring. At a lift of the point
on the polynomial line the relation implies second-order divisibility,
which supplies the second vanishing factor required by the contact
criterion.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

theorem square_dvd_relation {S : Type*} [CommRing S] {p q d : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d) (x y z t f : S)
    (he : x + x ^ d * y + z ^ p + t ^ q = 0)
    (hx : f ∣ x) (hz : f ∣ z) (ht : f ∣ t) : f ^ 2 ∣ x := by
  have hdvd : f ^ 2 ∣ x ^ d * y + z ^ p + t ^ q :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left ((pow_dvd_pow f hd).trans
      (pow_dvd_pow_of_dvd hx d)) _) ((pow_dvd_pow f hp).trans (pow_dvd_pow_of_dvd hz p)))
      ((pow_dvd_pow f hq).trans (pow_dvd_pow_of_dvd ht q))
  rw [add_assoc x, add_assoc x, add_eq_zero_iff_eq_neg] at he
  rwa [he, dvd_neg]

variable {K S L : Type*} [Field K] [CommRing S] [IsDomain S] [Algebra K S] [Field L]

/-- A negative power representation modulo a principal prime cannot
occur if the distinguished point lifts to the coefficient ring. -/
theorem no_residue_power {p q d m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hm : 2 ≤ m) (g y z t : S[X])
    [UniqueFactorizationMonoid (Pullback (-(X ^ m : K[X])) g)]
    (σ : S →+* L) (f : S) (hk : ∀ a, σ a = 0 ↔ f ∣ a)
    (Ω : S) (ω : L) (hΩ : σ Ω = ω)
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hg : eval ω (g.map σ) = 0) (hz : eval ω (z.map σ) = 0) (ht : eval ω (t.map σ) = 0)
    (H : S[X]) (h : (g + H ^ m).map σ = 0) : False := by
  have hσ : ∀ a : S[X], eval ω (a.map σ) = σ (eval Ω a) := by
    intro a
    rw [← hΩ, eval_map, eval₂_at_apply]
  rw [hσ] at hg hz ht
  have hh : σ (eval Ω H) = 0 := by
    have := congrArg (eval ω) h
    rw [hσ, eval_zero, eval_add, eval_pow, map_add, map_pow, hg, zero_add] at this
    exact eq_zero_of_pow_eq_zero this
  have hv := congrArg (eval Ω) he
  simp only [eval_add, eval_mul, eval_pow, eval_zero] at hv
  have hsq := square_dvd_relation hp hq hd _ _ _ _ f hv
    ((hk _).mp hg) ((hk _).mp hz) ((hk _).mp ht)
  have hsq' : f ^ 2 ∣ eval Ω (g + H ^ m) := by
    rw [eval_add, eval_pow]
    exact dvd_add hsq ((pow_dvd_pow _ hm).trans (pow_dvd_pow_of_dvd ((hk _).mp hh) _))
  have hs : ∃ G : S[X], g + H ^ m = C f * G ∧ f ∣ eval Ω G := by
    obtain ⟨G, hG⟩ := (map_eq_zero_iff_C_dvd σ f hk _).mp h
    by_cases hf : f = 0
    · exact ⟨0, by simpa [hf] using hG, by simp⟩
    rw [hG, eval_mul, eval_C, pow_two, mul_dvd_mul_iff_left hf] at hsq'
    exact ⟨G, hG, hsq'⟩
  obtain ⟨G, hG, hdiv⟩ := hs
  let I := RingHom.ker (σ.comp (evalRingHom Ω))
  have hH : H ∈ I := hh
  have hf : C f ∈ I := by
    change σ (eval Ω (C f)) = 0
    rw [eval_C, hk]
  have hder : aeval H (derivative (-(X ^ m : K[X]))) ∈ I := by
    rw [derivative_neg, derivative_X_pow, map_neg, map_mul, map_pow, aeval_X]
    exact I.neg_mem (I.mul_mem_left _ (I.pow_mem_of_mem hH _ (by omega)))
  apply contact_of_factorial g (-(X ^ m : K[X])) (by simpa using hm) I
    (RingHom.ker_isPrime _).ne_top H (C f) G hder hf ((hk _).mpr hdiv)
  rw [map_neg, map_pow, aeval_X, eq_neg_add_iff_add_eq, add_comm, hG]

/-- A pure-power branch with smaller contact order would force the
forbidden specialization. -/
theorem no_pure_branch {p q d i : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (g y z t : S[X])
    [UniqueFactorizationMonoid (Pullback (-(X ^ p : K[X])) g)]
    (σ : S →+* L) (f : S) (hk : ∀ a, σ a = 0 ↔ f ∣ a)
    (Ω : S) (ω : L) (hΩ : σ Ω = ω)
    (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hg : eval ω (g.map σ) = 0) (hz : eval ω (z.map σ) = 0) (ht : eval ω (t.map σ) = 0)
    (hshape : g.map σ = C (-(eval ω (z.map σ /ₘ (X - C ω) ^ i) ^ p)) * (X - C ω) ^ (i * p)) :
    False := by
  let b := eval Ω (z /ₘ (X - C Ω) ^ i)
  have hb : σ b = eval ω (z.map σ /ₘ (X - C ω) ^ i) := by
    unfold b
    rw [← eval₂_at_apply, eval₂_eq_eval_map, map_divByMonic σ ((monic_X_sub_C Ω).pow i),
      Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, hΩ]
  apply no_residue_power (K := K) hp hq hd hp g y z t σ f hk Ω ω hΩ he hg hz ht
    (C b * (X - C Ω) ^ i)
  rw [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, map_C, Polynomial.map_pow,
    Polynomial.map_sub, map_X, map_C, hb, hΩ, hshape, mul_pow, ← pow_mul, ← map_pow,
    map_neg, neg_mul, neg_add_cancel]

end KorasRussell.PolynomialCover
