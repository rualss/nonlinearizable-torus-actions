module

public import KorasRussell.Cylinders.Coordinates.ParameterReduction
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# A denominator cannot separate points over a simple branch

Suppose two evaluations agree on k[x,u] above a simple root in u at x=0.
An element regular in the larger factorial ring and rational over k[x,u]
cannot distinguish the two points. Repeatedly clear a fixed local
multiplier and divide by x. A prime above x bounds the number of steps.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Coordinates

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
variable {x u f : R}

theorem evaluations_agree (ε η : R →ₐ[k] k) (hx : ε x = η x) (hu : ε u = η u)
    (hf : f ∈ Algebra.adjoin k {x,u}) : ε f = η f := by
  induction hf using Algebra.adjoin_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact hx
    · exact hu
  | algebraMap c => rw [ε.commutes, η.commutes]
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

variable [IsDomain R] [UniqueFactorizationMonoid R]
variable {v q d : R} {P : k[X]} {c r : k}

theorem same_branch (ε η : R →ₐ[k] k) (hx : ε x = 0) (hx' : η x = 0) (hxn : x ≠ 0)
    (hu : ε u = r) (hu' : η u = r) (h : P.eval r = c) (hd : (derivative P).eval r ≠ 0)
    (he : aeval u P + x*v = algebraMap k R c) (hv : v ∈ Algebra.adjoin k {x,u})
    (hq : Prime q) (hq' : q ∣ x) (hε : ε q = 0)
    (hd₁ : d ∈ Algebra.adjoin k {x,u}) (hd₂ : d*q ∈ Algebra.adjoin k {x,u}) (hd₀ : d ≠ 0) :
    η q = 0 := by
  by_contra hn
  let S := Algebra.adjoin k {x,u}
  obtain ⟨b,hb,hb',a,ha,hab⟩ := simple_root h hd he hv ε hu
  have hc : IsRelPrime q b :=
    hq.irreducible.isRelPrime_iff_not_dvd.mpr (fun hq =>
      hb' (zero_dvd_iff.mp (hε ▸ _root_.map_dvd ε hq)))
  have step (D : R) (hD : D ∈ S) (hDQ : D*q ∈ S) :
      ∃ D' ∈ S, D'*q ∈ S ∧ b*D=x*D' := by
    have h₀ : ε (D*q) = 0 := by rw [map_mul,hε,mul_zero]
    have h₁ : ε D = 0 := by
      have hh := evaluations_agree ε η (hx.trans hx'.symm) (hu.trans hu'.symm) hDQ
      rw [h₀, map_mul] at hh
      exact (evaluations_agree ε η (hx.trans hx'.symm) (hu.trans hu'.symm) hD).trans
        ((mul_eq_zero.mp hh.symm).resolve_right hn)
    obtain ⟨D',hD',he₁⟩ := denominator_reduction hb ha hab ε hx hu hD
    obtain ⟨E',hE',he₂⟩ := denominator_reduction hb ha hab ε hx hu hDQ
    rw [h₁,map_zero,sub_zero] at he₁
    rw [h₀,map_zero,sub_zero,← mul_assoc,he₁,mul_assoc] at he₂
    exact ⟨D',hD',(mul_left_cancel₀ hxn he₂).symm ▸ hE',he₁⟩
  have hi (n : ℕ) : ∃ t ∈ S, t*q ∈ S ∧ b^n*d=x^n*t := by
    induction n with
    | zero => exact ⟨d,hd₁,hd₂,by simp⟩
    | succ n ih =>
      obtain ⟨D,hD,hDQ,he'⟩ := ih
      obtain ⟨D',hD',hDQ',he''⟩ := step D hD hDQ
      refine ⟨D',hD',hDQ',?_⟩
      rw [pow_succ' b,mul_assoc,he',mul_left_comm,he'',pow_succ x,mul_assoc]
  obtain ⟨n,hn⟩ := FiniteMultiplicity.of_prime_left hq hd₀
  obtain ⟨t,_,_,ht⟩ := hi (n+1)
  exact hn ((hc.pow_left.pow_right (n := n+1)).dvd_of_dvd_mul_left
    (by rw [ht]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hq' _) _))

end KorasRussell.Cylinders.Coordinates
