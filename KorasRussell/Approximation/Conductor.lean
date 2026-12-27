module

public import KorasRussell.Approximation.Parameter
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Tactic.LinearCombination

/-!
# Quadratic generators and conductors

A nonmonic quadratic equation suffices when multiplication by the
leading coefficient reflects membership in the closed algebra. We also
give an error estimate for recovering the generator modulo a conductor.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx

open Filter Topology

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Endomorphisms, given by multiplication, of the conductor test module
consisting of elements `b` with `b,xb` in the given subalgebra. -/
def stabilizer (S : Subalgebra k R) (x : R) : Subalgebra k R where
  carrier := {r | ∀ b ∈ S, x*b ∈ S → r*b ∈ S ∧ x*(r*b) ∈ S}
  algebraMap_mem' c b hb hx := ⟨S.mul_mem (S.algebraMap_mem _) hb, by
    rw [mul_left_comm]; exact S.mul_mem (S.algebraMap_mem _) hx⟩
  zero_mem' _ _ _ := by simp
  one_mem' _ h h' := by simpa using And.intro h h'
  add_mem' {r s} hr hs b hb hx := by
    rw [add_mul, mul_add]
    exact ⟨S.add_mem (hr b hb hx).1 (hs b hb hx).1,
      S.add_mem (hr b hb hx).2 (hs b hb hx).2⟩
  mul_mem' {r s} hr hs b hb hx := by
    rw [mul_assoc]
    exact hr _ (hs b hb hx).1 (hs b hb hx).2

theorem le_stabilizer (S : Subalgebra k R) (x : R) : S ≤ stabilizer S x := by
  intro r hr b hb hx
  exact ⟨S.mul_mem hr hb, by rw [mul_left_comm]; exact S.mul_mem hr hx⟩

theorem quadratic_conductor {S : Subalgebra k R} {x E a b c : R}
    (gen : ∀ U : Subalgebra k R, S ≤ U → x ∈ U → ∀ r : R, r ∈ U)
    (cancel : ∀ z, a*z ∈ S → z ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (poly : a*x^2 + b*x + c = 0) (hE : E ∈ S) (hex : E*x ∈ S) :
    ∀ r : R, E*r ∈ S := by
  have h : x ∈ stabilizer S x := by
    intro z hz hxz
    refine ⟨hxz, cancel _ ?_⟩
    rw [show a*(x*(x*z)) = -(b*(x*z)+c*z) by linear_combination z*poly]
    exact S.neg_mem (S.add_mem (S.mul_mem hb hxz) (S.mul_mem hc hz))
  intro r
  rw [mul_comm]
  exact (gen _ (le_stabilizer S x) h r E hE (by rwa [mul_comm])).1

theorem Parameter.all_of_integral (M : Parameter k R) {S : Subalgebra k R}
    (hs : M.s ∈ S) (h : M.O ≤ S) (a : R) : a ∈ S := by
  obtain ⟨m, hm⟩ := M.clear a
  simpa only [M.cancel] using S.mul_mem (S.pow_mem hs m) (h hm)

theorem Parameter.Compatible.cancel_one_add [TopologicalSpace R]
    {M : Parameter k R} (hM : M.Compatible)
    {S : Subalgebra k R} (hs : IsClosed (S : Set R)) {a : R} (ha : a ∈ S)
    (ha' : a ∈ M.ball 1) (z : R) (h : (1+a)*z ∈ S) : z ∈ S := by
  obtain ⟨b,hb,hb'⟩ := ha'
  rw [pow_one] at hb'
  obtain ⟨m, hm⟩ := M.clear z
  have H (j : ℕ) : ∃ w ∈ S, M.t^m*(z-w) ∈ M.ball j := by
    induction j with
    | zero => exact ⟨0, S.zero_mem, by simpa using hm⟩
    | succ j ih =>
      obtain ⟨w, hw, u, hu, he⟩ := ih
      refine ⟨(1+a)*z - a*w, S.sub_mem h (S.mul_mem ha hw), -(b*u),
        M.O.neg_mem (M.O.mul_mem hb hu), ?_⟩
      rw [hb', pow_succ]
      linear_combination -M.t*b*he
  apply hs.closure_subset
  rw [hM.mem_closure]
  intro i
  obtain ⟨w,hw,u,hu,he⟩ := H (m+i)
  rw [pow_add, mul_assoc] at he
  refine ⟨w,hw,?_⟩
  rw [← neg_sub z, neg_mem_iff]
  exact ⟨u,hu,M.cancel_left m he⟩

/-- Errors under an inexact Newton iteration. -/
def errorStep (b c x : R) : R := x*b - c*x^2

theorem error_order (I : Ideal R) {e b : R} (he : e ∈ I) (hb : b ∈ I)
    (c : R) (n : ℕ) : (errorStep b c)^[n] e ∈ I^(n+1) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', errorStep, pow_succ]
    refine (I^(n+1)*I).sub_mem (Ideal.mul_mem_mul ih hb) ?_
    rw [sq]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_mul ih (Ideal.pow_le_self (by omega) ih))

theorem error_small {e b t : R} (he : e ∈ (Ideal.span {t}).radical)
    (hb : b ∈ (Ideal.span {t}).radical) (c : R) (i : ℕ) :
    ∃ n : ℕ, t^i ∣ (errorStep b c)^[n] e := by
  let I := Ideal.span {e,b}
  have hI : I ≤ (Ideal.span {t}).radical := by
    rw [show I = _ from rfl, Ideal.span_le]
    intro a ha
    rcases (show a = e ∨ a = b from ha) with rfl | rfl
    · exact he
    · exact hb
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hI
    (Submodule.fg_def.mpr ⟨{e,b}, by simp [I]⟩)
  have he' : e ∈ I := Ideal.subset_span (by simp)
  have hb' : b ∈ I := Ideal.subset_span (by simp)
  refine ⟨m*i, ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  apply pow_le_pow_left hm i
  rw [← pow_mul]
  exact Ideal.pow_le_pow_right (Nat.le_succ _) (error_order I he' hb' c _)

end KorasRussell.Approx
