module

public import KorasRussell.Approximation.Finite

/-!
# Newton approximation on a conductor quotient

All iterates are polynomials in the observations. The error computation
takes place in a finite algebra over the image of the integral subalgebra.
In particular the Newton multiplier itself need not be integral.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx
open Ideal

variable {k R Q : Type*} [CommRing k] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q]

theorem radical_test {a t : R} (h : ∀ P : Ideal R, P.IsPrime →
    Ideal.Quotient.mk P t = 0 → Ideal.Quotient.mk P a = 0) :
    a ∈ (Ideal.span {t}).radical := by
  rw [Ideal.radical_eq_sInf]
  apply Ideal.mem_sInf.mpr
  intro P hP
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h P hP.2
    (Ideal.Quotient.eq_zero_iff_mem.mpr (hP.1 (Ideal.subset_span (by simp)))))

/-- The error is a quadratic polynomial with two integral coefficients. -/
theorem error_identity {a b c v : R} (h : a*v^2+b*v+c = 0) (l w : R) :
    w-l*(a*w^2+b*w+c)-v = errorStep (1-l*(2*a*v+b)) (a*l) (w-v) := by
  unfold errorStep
  linear_combination -l*h

theorem error_map (π : R →ₐ[k] Q)
    {a b c v : R} (h : π a * π v ^ 2 + π b * π v + π c = 0)
    (l w : R) (n : ℕ) :
    π ((fun z => z-l*(a*z^2+b*z+c))^[n] w - v) =
      (errorStep (π (1-l*(2*a*v+b))) (π (a*l)))^[n] (π (w-v)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (errorStep _ _),
      ← ih, map_sub, map_sub, map_mul, map_add, map_add, map_mul, map_pow, map_mul]
    rw [error_identity h]
    simp only [map_sub, map_one, map_mul, map_ofNat, map_add]

variable {B : Subalgebra k Q} {T : Subalgebra B Q}

theorem error_coe (e b c : T) (n : ℕ) :
    (((errorStep b c)^[n] e : T) : Q) = (errorStep (b:Q) (c:Q))^[n] (e:Q) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (errorStep (b:Q) _)]
    simp only [errorStep, Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow]
    exact congrArg (errorStep (b:Q) (c:Q)) ih

/-- Bounded remainders for a polynomial recursion in the quotient. -/
theorem Parameter.newton_estimate (M : Parameter k R) (π : R →ₐ[k] Q)
    (hπ : Function.Surjective π) (T : Subalgebra (M.O.map π) Q)
    [Module.Finite (M.O.map π) T] {u e b : T} (hu : (u:Q) = π M.t)
    (he : e ∈ (span {u}).radical) (hb : b ∈ (span {u}).radical) (c : T) (N : ℕ) :
    ∃ (m : ℕ) (z : R), z ∈ M.O ∧
      (errorStep (b:Q) (c:Q))^[m] (e:Q) = π M.t ^ N * π z := by
  obtain ⟨l,hl⟩ := M.bound π hπ T
  obtain ⟨m,y,hy⟩ := error_small he hb c (N+l)
  obtain ⟨z,hz,hz'⟩ := hl y
  change π z = π M.t^l * (y:Q) at hz'
  refine ⟨m,z,hz,?_⟩
  rw [← error_coe, hy, hz', ← mul_assoc, ← pow_add, ← hu]
  rfl

variable [TopologicalSpace R] {M : Parameter k R}

theorem Parameter.Compatible.newton (hM : M.Compatible)
    (π : R →ₐ[k] Q) (hπ : Function.Surjective π)
    {S : Subalgebra k R} (hS : IsClosed (S : Set R))
    (hk : ∀ r, π r = 0 → r ∈ S)
    {a b c v l w : R} (hp : π a * π v ^ 2 + π b * π v + π c = 0)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hl : l ∈ S) (hw : w ∈ S)
    (T : Subalgebra (M.O.map π) Q) [Module.Finite (M.O.map π) T]
    {u e d f : T} (hu : (u:Q) = π M.t)
    (he : (e:Q) = π (w-v)) (hd : (d:Q) = π (1-l*(2*a*v+b))) (hf : (f:Q) = π (a*l))
    (he' : e ∈ (span {u}).radical) (hd' : d ∈ (span {u}).radical) :
    v ∈ S := by
  let step := fun z : R => z-l*(a*z^2+b*z+c)
  have hs (i : ℕ) : step^[i] w ∈ S := by
    induction i with
    | zero => exact hw
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact S.sub_mem ih (S.mul_mem hl (S.add_mem
        (S.add_mem (S.mul_mem ha (S.pow_mem ih _)) (S.mul_mem hb ih)) hc))
  apply hM.recover π hS hk
  intro N
  obtain ⟨m,z,hz,hm⟩ := M.newton_estimate π hπ T hu he' hd' f N
  rw [he, hd, hf, ← error_map π hp] at hm
  exact ⟨_,hs m,z,hz,hm⟩

end KorasRussell.Approx
