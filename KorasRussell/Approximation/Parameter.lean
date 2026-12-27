module

public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

/-!
# Approximation in a ring with a distinguished parameter

The ring is obtained by inverting a single parameter in a subalgebra.
Powers of the parameter times this subalgebra form a fundamental system
of neighbourhoods of zero. We use this topology for the *localized*
completion, where the principal ideal of the parameter is the unit ideal.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx

open Filter Topology
open scoped Pointwise

/-- An integral subalgebra and a parameter with a specified inverse. -/
structure Parameter (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] where
  t : R
  s : R
  ts : t*s = 1
  O : Subalgebra k R
  integral : t ∈ O
  clear : ∀ a : R, ∃ n : ℕ, t^n * a ∈ O

namespace Parameter

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (M : Parameter k R)

theorem st : M.s*M.t = 1 := (mul_comm _ _).trans M.ts

@[simp] theorem cancel (n : ℕ) (a : R) : M.s^n * (M.t^n * a) = a := by
  rw [← mul_assoc, ← mul_pow, M.st, one_pow, one_mul]

@[simp] theorem cancel' (n : ℕ) (a : R) : M.t^n * (M.s^n * a) = a := by
  rw [← mul_assoc, ← mul_pow, M.ts, one_pow, one_mul]

theorem cancel_left (n : ℕ) {a b : R} (h : M.t^n*a = M.t^n*b) : a = b := by
  simpa only [M.cancel] using congrArg (M.s^n * ·) h

/-- The order-n neighbourhood of zero. -/
def ball (n : ℕ) : AddSubgroup R where
  carrier := {a | ∃ b ∈ M.O, a = M.t^n*b}
  zero_mem' := ⟨0, M.O.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨_, M.O.add_mem hu hv, (mul_add _ _ _).symm⟩
  neg_mem' := by
    rintro a ⟨u, hu, rfl⟩
    exact ⟨_, M.O.neg_mem hu, (mul_neg _ _).symm⟩

theorem mem_ball {a : R} {n : ℕ} : a ∈ M.ball n ↔ M.s^n * a ∈ M.O := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [M.cancel]
  · intro h
    exact ⟨_, h, (M.cancel' _ _).symm⟩

@[simp] theorem ball_zero (a : R) : a ∈ M.ball 0 ↔ a ∈ M.O := by
  simp [M.mem_ball]

theorem ball_mono {i j : ℕ} (h : i ≤ j) : M.ball j ≤ M.ball i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
  rintro a ⟨b, hb, rfl⟩
  exact ⟨_, M.O.mul_mem (M.O.pow_mem M.integral l) hb, by rw [pow_add, mul_assoc]⟩

theorem ball_basis : RingSubgroupsBasis M.ball := by
  apply RingSubgroupsBasis.of_comm
  · intro i j
    exact ⟨max i j, le_inf (M.ball_mono (le_max_left _ _)) (M.ball_mono (le_max_right _ _))⟩
  · intro i
    refine ⟨i, ?_⟩
    rintro _ ⟨x, ⟨a, ha, rfl⟩, y, hy, rfl⟩
    have hy' := (M.ball_zero y).mp (M.ball_mono (Nat.zero_le i) hy)
    exact ⟨_, M.O.mul_mem ha hy', mul_assoc _ _ _⟩
  · intro x i
    obtain ⟨m, hm⟩ := M.clear x
    refine ⟨i+m, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨_, M.O.mul_mem hm ha, by rw [pow_add]; ring⟩

@[instance_reducible] def topology : TopologicalSpace R := M.ball_basis.topology

theorem topologicalRing : letI := M.topology; IsTopologicalRing R :=
  M.ball_basis.toRingFilterBasis.isTopologicalRing

/-- Compatibility with the chosen ring topology. -/
def Compatible [TopologicalSpace R] : Prop :=
  ∀ a : R, (𝓝 a).HasBasis (fun _ : ℕ => True) (fun n => {b | b - a ∈ M.ball n})

theorem compatible : letI := M.topology; M.Compatible := M.ball_basis.hasBasis_nhds

variable [TopologicalSpace R] {M}

theorem Compatible.mem_closure (hM : M.Compatible) {a : R} {S : Set R} :
    a ∈ closure S ↔ ∀ n : ℕ, ∃ b ∈ S, b - a ∈ M.ball n := by
  simpa only [Set.mem_ofPred_eq, forall_const] using
    (mem_closure_iff_nhds_basis (t := S) (hM a))

theorem Compatible.near (hM : M.Compatible) (a : R) (n : ℕ) :
    ∀ᶠ b in 𝓝 a, b-a ∈ M.ball n :=
  (hM a).mem_of_mem (i := n) trivial

theorem Compatible.tendsto_pow (hM : M.Compatible) :
    Tendsto (fun n : ℕ => M.t^n) atTop (𝓝 0) := by
  rw [(hM 0).tendsto_right_iff]
  intro i _
  filter_upwards [eventually_ge_atTop i] with n hn
  rw [sub_zero]
  exact M.ball_mono hn ⟨1, M.O.one_mem, (mul_one _).symm⟩

theorem Compatible.closed_integral (hM : M.Compatible) : IsClosed (M.O : Set R) := by
  apply isClosed_of_closure_subset
  intro a ha
  obtain ⟨b, hb, hd⟩ := hM.mem_closure.mp ha 0
  have hh := M.O.sub_mem hb ((M.ball_zero _).mp hd)
  rwa [sub_sub_cancel] at hh

/-- Approximation to order one inside a smaller integral subalgebra
can be iterated, provided the remainders stay in that subalgebra. -/
theorem Compatible.dense_of_mod (hM : M.Compatible) {U S : Subalgebra k R}
    (hu : U ≤ M.O) (hs : IsClosed (S : Set R)) (ht : M.t ∈ S)
    (h : ∀ a ∈ U, ∃ b ∈ S, ∃ r ∈ U, a = b + M.t*r) : U ≤ S := by
  intro a ha
  have ha' (n : ℕ) : ∃ b ∈ S, ∃ r ∈ U, a = b + M.t^n*r := by
    induction n with
    | zero => exact ⟨0, S.zero_mem, a, ha, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, r, hr, he⟩ := ih
      obtain ⟨c, hc, z, hz, he'⟩ := h r hr
      exact ⟨_, S.add_mem hb (S.mul_mem (S.pow_mem ht n) hc), z, hz,
        by rw [he, he', pow_succ]; ring⟩
  apply hs.closure_subset
  rw [hM.mem_closure]
  intro n
  obtain ⟨b, hb, r, hr, he⟩ := ha' n
  exact ⟨b, hb, -r, M.O.neg_mem (hu hr), by rw [he]; ring⟩

theorem Compatible.full_of_integral (hM : M.Compatible) {S : Subalgebra k R}
    (hs : IsClosed (S : Set R)) (ht : M.t ∈ S) (hi : M.s ∈ S)
    (h : ∀ a ∈ M.O, ∃ b ∈ S, ∃ r ∈ M.O, a = b + M.t*r) : ∀ a : R, a ∈ S := by
  have hO := hM.dense_of_mod le_rfl hs ht h
  intro a
  obtain ⟨n, hn⟩ := M.clear a
  simpa only [M.cancel] using S.mul_mem (S.pow_mem hi n) (hO hn)

end Parameter
end KorasRussell.Approx
