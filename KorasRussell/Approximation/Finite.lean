module

public import KorasRussell.Approximation.Conductor
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Returning from a finite algebra of integral representatives

Finite generation as a module makes the loss of precision uniform.
The proof also works in a zero quotient or in a quotient with nilpotents.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx

variable {k R Q : Type*} [CommRing k] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q]

/-- A fixed power of the parameter takes every element of a finite
extension of the integral subalgebra back into that subalgebra. -/
theorem clear_finite (B : Subalgebra k Q) {t : Q} (ht : t ∈ B)
    (h : ∀ a : Q, ∃ n : ℕ, t^n*a ∈ B) (T : Subalgebra B Q) [Module.Finite B T] :
    ∃ n : ℕ, ∀ a : T, t^n * (a : Q) ∈ B := by
  obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp (Module.Finite.fg_top (R := B) (M := T))
  choose m hm using h
  obtain ⟨N,hN⟩ := (hs.image (fun a : T => m a.val)).bddAbove
  refine ⟨N, fun a => ?_⟩
  have ha : a ∈ Submodule.span B s := hspan.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem a ha =>
    have H : m a.val ≤ N := hN (Set.mem_image_of_mem _ ha)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le H
    rw [hr, pow_add, mul_comm (t^m _), mul_assoc]
    exact B.mul_mem (B.pow_mem ht _) (hm _)
  | zero => simp
  | add x y _ _ hx hy =>
    change t^N * (x.val + y.val) ∈ B
    rw [mul_add]
    exact B.add_mem hx hy
  | smul a b _ hb =>
    change t^N * (a.val * b.val) ∈ B
    rw [mul_left_comm]
    exact B.mul_mem a.property hb

theorem Parameter.bound (M : Parameter k R) (π : R →ₐ[k] Q)
    (hπ : Function.Surjective π) (T : Subalgebra (M.O.map π) Q)
    [Module.Finite (M.O.map π) T] :
    ∃ n : ℕ, ∀ a : T, π M.t ^ n * (a : Q) ∈ M.O.map π := by
  apply clear_finite _ (show π M.t ∈ M.O.map π from ⟨_, M.integral, rfl⟩)
  intro a
  obtain ⟨b, rfl⟩ := hπ a
  obtain ⟨n, hn⟩ := M.clear b
  exact ⟨n, _, hn, by rw [map_mul, map_pow]; rfl⟩

/-- A radical hypothesis in a finite subalgebra gives genuine
arbitrarily high orders back in the base. -/
theorem Parameter.high_pow (M : Parameter k R) (π : R →ₐ[k] Q)
    (hπ : Function.Surjective π) (T : Subalgebra (M.O.map π) Q)
    [Module.Finite (M.O.map π) T] {u v : T} (hu : (u : Q) = π M.t)
    (hv : v ∈ (Ideal.span {u}).radical) (N : ℕ) :
    ∃ (m : ℕ) (a : R), a ∈ M.O ∧ (v : Q)^m = π M.t ^ N * π a := by
  obtain ⟨l, hl⟩ := M.bound π hπ T
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hv
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨a, ha, he⟩ := hl (z^(N+l))
  refine ⟨m*(N+l), a, ha, ?_⟩
  have hh : (v : Q)^m = π M.t * (z : Q) := by
    rw [← hu]
    exact congrArg (fun w : T => (w : Q)) hz
  change π a = π M.t ^ l * ((z^(N+l) : T) : Q) at he
  rw [pow_mul, hh, mul_pow, pow_add, he, mul_assoc]
  rfl

variable [TopologicalSpace R]

/-- Approximation in the quotient by a conductor lifts to the
original closed subalgebra. -/
theorem Parameter.Compatible.recover {M : Parameter k R} (hM : M.Compatible)
    (π : R →ₐ[k] Q) {S : Subalgebra k R} (hs : IsClosed (S : Set R))
    (hk : ∀ r, π r = 0 → r ∈ S) (x : R)
    (h : ∀ n : ℕ, ∃ b ∈ S, ∃ a ∈ M.O, π (b-x) = π M.t ^ n * π a) : x ∈ S := by
  apply hs.closure_subset
  rw [hM.mem_closure]
  intro n
  obtain ⟨b, hb, a, ha, he⟩ := h n
  have hh : b - x - M.t^n*a ∈ S := hk _ (by rw [map_sub, he, map_mul, map_pow, sub_self])
  exact ⟨_, S.sub_mem hb hh, a, ha, by ring⟩

end KorasRussell.Approx
