module

public import KorasRussell.Cylinders.Linear.FibreData
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Tactic.NormNum

/-!
# Coprimality in a general principal fibre

The preimage of a common prime divisor in a fibre is a two-generated
prime ideal. Krull's height theorem makes it minimal over the two
original functions. Finiteness of minimal primes leaves only finitely
many exceptional parameter values.
-/

public section

open Ideal

namespace KorasRussell.Cylinders.Linear

variable {k B N : Type*} [Field k] [CommRing B] [CommRing N] [Algebra k B] [Algebra k N]

private theorem preimage_pair {ρ : B →ₐ[k] N} {x : B} (h : Ordinary ρ x) (g : B) :
    (span {ρ g}).comap ρ.toRingHom = span {x,g} := by
  ext b
  rw [mem_comap, mem_span_singleton, mem_span_pair]
  change ρ g ∣ ρ b ↔ _
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨v, rfl⟩ := h.surjective c
    have hz : ρ (b - g*v) = 0 := by rw [map_sub, map_mul, hc, sub_self]
    obtain ⟨u, hu⟩ := (h.kernel _).mp hz
    exact ⟨u, v, by rw [mul_comm u, ← hu, mul_comm v, sub_add_cancel]⟩
  · rintro ⟨u,v,rfl⟩
    rw [map_add, map_mul, map_mul, (h.kernel _).mpr (dvd_refl _), mul_zero, zero_add]
    exact dvd_mul_left _ _

private theorem height_pair [IsNoetherianRing B] {P : Ideal B} [P.IsPrime]
    {x y : B} (he : P = span {x,y}) : P.height ≤ 2 := by
  have hm : P ∈ (span {x,y}).minimalPrimes := by
    rw [← he]
    exact ⟨⟨inferInstance, le_rfl⟩, fun _ h _ => h.2⟩
  have h := Ideal.height_le_ncard_of_mem_minimalPrimes_span
    ((Set.finite_singleton y).insert x) hm
  have h₂ : ({x,y} : Set B).ncard ≤ 2 := by
    apply (Set.ncard_insert_le x {y}).trans
    simp
  exact h.trans (by exact_mod_cast h₂)

private theorem pair_minimal [IsDomain B] {f c : B} (hf : Prime f) (hn : ¬ f ∣ c)
    {P : Ideal B} [P.IsPrime] (hP : P.height ≤ 2) (h₁ : f ∈ P) (h₂ : c ∈ P) :
    P ∈ (span {f,c}).minimalPrimes := by
  have : (span {f}).IsPrime := (span_singleton_prime hf.ne_zero).mpr hf
  have hle : span {f,c} ≤ P := by
    apply span_le.mpr
    intro b hb
    rcases (show b = f ∨ b = c from hb) with rfl | rfl
    · exact h₁
    · exact h₂
  refine ⟨⟨inferInstance, hle⟩, ?_⟩
  rintro Q ⟨hQ, hq⟩ hqp
  by_contra hpn
  have hb : (⊥ : Ideal B) < span {f} :=
    bot_lt_iff_ne_bot.mpr (span_singleton_eq_bot.not.mpr hf.ne_zero)
  have hstrict : span {f} < Q := by
    apply lt_of_le_not_ge ((span_singleton_le_iff_mem _).mpr (hq (subset_span (by simp))))
    intro he
    exact hn (mem_span_singleton.mp (he (hq (subset_span (by simp)))))
  have h₀ := Ideal.height_add_one_le_of_lt_of_isPrime hb
  have h₃ := Ideal.height_add_one_le_of_lt_of_isPrime hstrict
  have h₄ := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_not_ge hqp hpn)
  have h₅ : (0 : ℕ∞) + 1 + 1 + 1 ≤ 2 := calc
    _ ≤ (⊥ : Ideal B).height + 1 + 1 + 1 := by gcongr; exact bot_le
    _ ≤ (span {f}).height + 1 + 1 := by gcongr
    _ ≤ Q.height + 1 := by gcongr
    _ ≤ 2 := h₄.trans hP
  norm_num at h₅

private theorem finite_levels (x : B) (P : Ideal B) (hP : P.IsPrime) :
    {α : k | x - algebraMap k B α ∈ P}.Finite := by
  apply Set.Subsingleton.finite
  intro α hα β hβ
  by_contra hne
  have hu : algebraMap k B (α-β) ∈ P := by
    have hw := P.sub_mem (show x - algebraMap k B β ∈ P from hβ)
      (show x - algebraMap k B α ∈ P from hα)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at hw
  exact hP.ne_top (P.eq_top_of_isUnit_mem hu ((isUnit_iff_ne_zero.mpr
    (sub_ne_zero.mpr hne)).map _))

/-- The excluded set depends only on x, f and c in the original ring. -/
theorem generic_coprime [IsDomain B] [IsNoetherianRing B]
    [IsDomain N] [UniqueFactorizationMonoid N] (x : B)
    {f c : B} (hf : Prime f) (hn : ¬ f ∣ c) :
    ∃ S : Set k, S.Finite ∧ ∀ α : k, α ∉ S → ∀ ρ : B →ₐ[k] N,
      Ordinary ρ (x - algebraMap k B α) → ρ f ≠ 0 → IsRelPrime (ρ f) (ρ c) := by
  let L (P : Ideal B) := {α : k | x - algebraMap k B α ∈ P}
  let U := (span {f,c}).minimalPrimes
  refine ⟨⋃ P ∈ U, L P, ?_, ?_⟩
  · exact (Ideal.finite_minimalPrimes_of_isNoetherianRing B _).biUnion
      (fun P hP => finite_levels _ _ hP.1.1)
  intro α hα ρ hρ hf' u hu hv
  by_contra hnu
  obtain ⟨g, hg, hgu⟩ := WfDvdMonoid.exists_irreducible_factor hnu
    (ne_zero_of_dvd_ne_zero hf' hu)
  obtain ⟨w, hw⟩ := hρ.surjective g
  let P := (span {g}).comap ρ.toRingHom
  have : (span {g}).IsPrime := (span_singleton_prime hg.ne_zero).mpr hg.prime
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have he : P = span {x - algebraMap k B α,w} := by
    rw [← preimage_pair hρ w, hw]
  have hp := height_pair he
  have h₁ : f ∈ P := mem_comap.mpr (mem_span_singleton.mpr (hgu.trans hu))
  have h₂ : c ∈ P := mem_comap.mpr (mem_span_singleton.mpr (hgu.trans hv))
  have h₃ : α ∈ L P := by
    change x - algebraMap k B α ∈ P
    rw [he]
    exact subset_span (by simp)
  exact hα (Set.mem_iUnion₂_of_mem (pair_minimal hf hn hp h₁ h₂) h₃)

end KorasRussell.Cylinders.Linear
