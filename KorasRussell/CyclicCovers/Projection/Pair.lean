module

public import KorasRussell.CyclicCovers.Contact
public import Mathlib.Tactic.LinearCombination

/-! # The conormal contribution of a principal coefficient divisor -/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover.Projection

variable {R : Type*} [CommRing R]

theorem square_of_pair {f h b : R} {I : Ideal R} (hI : I = Ideal.span {f,h})
    (hb : b ∈ I ^ 2) :
    ∃ a ∈ I, ∃ c : R, b = f * a + h ^ 2 * c := by
  rw [pow_two] at hb
  refine Submodule.mul_induction_on hb ?_ ?_
  · intro x hx y hy
    rw [hI, Ideal.mem_span_pair] at hx hy
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨(a*c) * f + (a*d + b*c) * h, ?_, b*d, by ring⟩
    rw [hI, Ideal.mem_span_pair]
    exact ⟨_,_,rfl⟩
  · intro x y hx hy
    obtain ⟨a, ha, b, rfl⟩ := hx
    obtain ⟨c, hc, d, rfl⟩ := hy
    exact ⟨a+c, I.add_mem ha hc, b+d, by ring⟩

theorem cancel_in_square [IsDomain R] {f h b : R} {I : Ideal R}
    (hI : I = Ideal.span {f,h}) (hf : Prime f) (hn : ¬ f ∣ h)
    (hb : f * b ∈ I ^ 2) : b ∈ I := by
  obtain ⟨a, ha, c, he⟩ := square_of_pair hI hb
  have hd : f ∣ h ^ 2 * c := ⟨b-a, by rw [mul_sub]; linear_combination -he⟩
  obtain ⟨d,rfl⟩ := (hf.dvd_or_dvd hd).resolve_left (fun h' ↦ hn (hf.dvd_of_dvd_pow h'))
  have he' : b = a + h ^ 2 * d := by
    apply mul_left_cancel₀ hf.ne_zero
    linear_combination he
  rw [he']
  exact I.add_mem ha (I.mem_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
    (show h ∈ I by rw [hI]; exact Ideal.subset_span (by simp)))

theorem in_square {p q d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {x y z t : R} (he : x + x ^ d * y + z ^ p + t ^ q = 0)
    {I : Ideal R} (hx : x ∈ I) (hz : z ∈ I) (ht : t ∈ I) : x ∈ I ^ 2 := by
  rw [add_assoc x, add_assoc x, add_eq_zero_iff_eq_neg] at he
  rw [he]
  apply (I ^ 2).neg_mem
  apply (I ^ 2).add_mem
  · apply (I ^ 2).add_mem
    · exact (I ^ 2).mul_mem_right _ (Ideal.pow_le_pow_right hd (Ideal.pow_mem_pow hx d))
    · exact Ideal.pow_le_pow_right hp (Ideal.pow_mem_pow hz p)
  · exact Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow ht q)

theorem no_power_in_pair {K : Type*} [Field K] [IsDomain R] [Algebra K R]
    {m : ℕ} (hm : 2 ≤ m) (x : R)
    [UniqueFactorizationMonoid (Pullback (X ^ m : K[X]) x)]
    {f h H : R} {I : Ideal R} (hI : I = Ideal.span {f,h}) (hproper : I ≠ ⊤)
    (hf : Prime f) (hn : ¬ f ∣ h) (hx : x ∈ I ^ 2) (hH : H ∈ I) :
    ¬ f ∣ x - H ^ m := by
  rintro ⟨G, hG⟩
  have hF : f ∈ I := by rw [hI]; exact Ideal.subset_span (by simp)
  have hh : H ^ m ∈ I ^ 2 := Ideal.pow_le_pow_right hm (Ideal.pow_mem_pow hH m)
  have hg := cancel_in_square hI hf hn (hG ▸ (I ^ 2).sub_mem hx hh)
  have hder : aeval H (derivative (X ^ m : K[X])) ∈ I := by
    rw [derivative_X_pow, _root_.map_mul, _root_.map_pow, aeval_X]
    exact I.mul_mem_left _ (I.pow_mem_of_mem hH _ (by omega))
  apply contact_of_factorial x (X ^ m : K[X]) (by rw [natDegree_X_pow]; exact hm)
    I hproper H f G hder hF hg
  rw [_root_.map_pow, aeval_X]
  exact sub_eq_iff_eq_add'.mp hG

end KorasRussell.PolynomialCover.Projection
