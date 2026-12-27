module

public import KorasRussell.Cylinders.Linear.Clearing
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Ring

/-!
# Two distinct divisors of the slope

Writing the normalization parameter as a reduced fraction suffices to
select the two columns used in the linear obstruction. A conductor power
allows all divisibility statements to descend to the actual fibre image.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]

/-- A prime divisor of the slope through the exceptional locus, together
with an auxiliary divisor that vanishes over b=0 on the corresponding surface. -/
structure Column (ρ : T[X] →ₐ[k] N) (a b : T) (l : N) (f : T) : Prop where
  prime : Prime f
  divides : f ∣ a
  vanishes : l ∣ coeffMap ρ f
  auxiliary : ∃ (v : T) (n m : ℕ) (r s : T), ¬ f ∣ v ∧ v ∣ a^n ∧ v^m = f*r + b*s

variable {ρ : T[X] →ₐ[k] N} {a b : T} {l : N}

private theorem cross_powers (h : Exceptional ρ (linear a b) l) {u v : T}
    (huv : coeffMap ρ u = l * coeffMap ρ v) :
    ∃ (m : ℕ) (G H : T[X]),
      coeffMap ρ (v^m) = coeffMap ρ u * ρ G ∧
      coeffMap ρ (u^m) = coeffMap ρ v * ρ H := by
  obtain ⟨r, hr⟩ := h.gap (C u) _ huv
  obtain ⟨n, hn⟩ := h.conductor
  obtain ⟨G, hG⟩ := hn (r^(n+1))
  obtain ⟨H, hH⟩ := hn (l^2 * coeffMap ρ v ^ (n+1))
  refine ⟨n+2, G, H, ?_, ?_⟩
  · rw [map_pow, huv, hr, hG, mul_pow, pow_add, pow_add r, pow_succ r]
    ring
  · rw [map_pow, huv, hH, mul_pow, pow_add, pow_add (coeffMap ρ v), pow_succ]
    ring

variable [IsDomain T] [UniqueFactorizationMonoid T] [IsDomain N]

omit [UniqueFactorizationMonoid T] in
private theorem ratio (h : Exceptional ρ (linear a b) l) (ha : a ≠ 0) :
    ∃ U V : T, U ≠ 0 ∧ coeffMap ρ U = l * coeffMap ρ V := by
  obtain ⟨m, hm⟩ := h.conductor
  obtain ⟨P, hP⟩ := hm l
  obtain ⟨Q, hQ⟩ := hm 1
  obtain ⟨r, u, hu⟩ := clear h.kernel P
  obtain ⟨s, v, hv⟩ := clear h.kernel Q
  have hn := (map_ne_zero_iff _ (coeffMap_injective ha h.kernel)).mpr ha
  have hl := h.prime.ne_zero
  have hu' : coeffMap ρ u ≠ 0 := by
    rw [← hu, hP]
    exact mul_ne_zero (pow_ne_zero _ hn) (mul_ne_zero (pow_ne_zero _ hl) hl)
  refine ⟨u * a^s, v * a^r, mul_ne_zero
    ((map_ne_zero_iff _ (coeffMap_injective ha h.kernel)).mp hu') (pow_ne_zero _ ha), ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, ← hu, ← hv, hP, hQ]
  ring

private theorem reduced_ratio (h : Exceptional ρ (linear a b) l) (ha : a ≠ 0) :
    ∃ u v : T, IsRelPrime u v ∧ u ≠ 0 ∧ v ≠ 0 ∧ coeffMap ρ u = l * coeffMap ρ v := by
  obtain ⟨U, V, hU, he⟩ := ratio h ha
  obtain ⟨u, v, c, hc, h₁, h₂⟩ := UniqueFactorizationMonoid.exists_reduced_factors U hU V
  have hcu := mul_ne_zero_iff.mp (show c*u ≠ 0 from h₁ ▸ hU)
  have hi := coeffMap_injective ha h.kernel
  rw [← h₁, ← h₂, map_mul, map_mul, mul_left_comm l] at he
  have hu := mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hcu.1) he
  refine ⟨u,v,hc,hcu.2,?_,hu⟩
  intro hv
  rw [hv, map_zero, mul_zero] at hu
  exact ((map_ne_zero_iff _ hi).mpr hcu.2) hu

omit [IsDomain N] in
private theorem divides_power (h : Exceptional ρ (linear a b) l) (ha : a ≠ 0) {u v : T}
    (hc : IsRelPrime u v) {m : ℕ} {G : T[X]} (hG : coeffMap ρ (v^m) = coeffMap ρ u * ρ G) :
    ∃ n : ℕ, u ∣ a^n := by
  obtain ⟨n,r,hr⟩ := clear h.kernel G
  refine ⟨n, hc.pow_right.dvd_of_dvd_mul_right (z := v^m) ?_⟩
  refine ⟨r, coeffMap_injective ha h.kernel ?_⟩
  rw [map_mul, map_pow, hG, map_mul, ← hr]
  ring

omit [IsDomain T] [IsDomain N] in
private theorem choose_prime (F : T →ₐ[k] N) (hl : Prime l) {u : T} (hu : u ≠ 0)
    (hd : l ∣ F u) : ∃ f : T, Prime f ∧ f ∣ u ∧ l ∣ F f := by
  induction u using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hu rfl).elim
  | unit a ha => exact (hl.not_isUnit (isUnit_of_dvd_unit hd (ha.map F))).elim
  | mul u f hu₀ hf ih =>
    rw [map_mul] at hd
    rcases hl.dvd_or_dvd hd with h | h
    · exact ⟨f, hf.prime, dvd_mul_right _ _, h⟩
    · obtain ⟨g, hg, hgu, hgl⟩ := ih hu₀ h
      exact ⟨g, hg, hgu.trans (dvd_mul_left _ _), hgl⟩

omit [IsDomain T] [UniqueFactorizationMonoid T] [IsDomain N] in
private theorem column_of_ratio (h : Exceptional ρ (linear a b) l) {f u v : T}
    (hc : IsRelPrime u v) (hf : Prime f) (hfu : f ∣ u) (hl : l ∣ coeffMap ρ f)
    (hu : ∃ n : ℕ, u ∣ a^n) (hv : ∃ n : ℕ, v ∣ a^n)
    {m : ℕ} {G : T[X]} (hG : coeffMap ρ (v^m) = coeffMap ρ u * ρ G) :
    Column ρ a b l f := by
  obtain ⟨n, hn⟩ := hu
  obtain ⟨i, hi⟩ := hv
  obtain ⟨r,s,he⟩ := descend_product h.kernel ⟨G, hG⟩
  refine ⟨hf, hf.dvd_of_dvd_pow (hfu.trans hn), hl, v, i, m, ?_⟩
  obtain ⟨w, hw⟩ := hfu
  exact ⟨w*r, s, fun hfv => hf.not_isUnit (hc ⟨w,hw⟩ hfv), hi, by rw [he, hw, mul_assoc]⟩

/-- Two relatively prime columns are forced by the missing first order. -/
theorem columns (h : Exceptional ρ (linear a b) l) (ha : a ≠ 0) :
    ∃ f g : T, Column ρ a b l f ∧ Column ρ a b l g ∧ IsRelPrime f g := by
  obtain ⟨u,v,hc,hu,hv,he⟩ := reduced_ratio h ha
  obtain ⟨m,G,H,hG,hH⟩ := cross_powers h he
  have hau := divides_power h ha hc hG
  have hav := divides_power h ha hc.symm hH
  obtain ⟨f,hf,hfu,hfl⟩ := choose_prime (coeffMap ρ) h.prime hu ⟨_,he⟩
  obtain ⟨g,hg,hgv,hgl⟩ := choose_prime (coeffMap ρ) h.prime hv (h.gap (C u) _ he)
  exact ⟨f, g, column_of_ratio h hc hf hfu hfl hau hav hG,
    column_of_ratio h hc.symm hg hgv hgl hav hau hH,
    (hc.of_dvd_left hfu).of_dvd_right hgv⟩

end KorasRussell.Cylinders.Linear
