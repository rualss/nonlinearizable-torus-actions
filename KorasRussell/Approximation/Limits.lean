module

public import KorasRussell.Approximation.Parameter

/-!
# Limits of elements from varying subalgebras

A scalar is in the limit algebra if it can be approximated along the
entire sequence, with the approximation at index i drawn from the i-th
algebra. A diagonal selection using the parameter powers proves closedness.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx
open Filter Topology

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R]

def limits (S : ℕ → Subalgebra k R) : Subalgebra k R where
  carrier := {a | ∃ f : ℕ → R, (∀ n, f n ∈ S n) ∧ Tendsto f atTop (𝓝 a)}
  zero_mem' := ⟨fun _ => 0, fun n => (S n).zero_mem, tendsto_const_nhds⟩
  one_mem' := ⟨fun _ => 1, fun n => (S n).one_mem, tendsto_const_nhds⟩
  algebraMap_mem' c := ⟨fun _ => algebraMap k R c, fun n => (S n).algebraMap_mem c,
    tendsto_const_nhds⟩
  add_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    exact ⟨_, fun n => (S n).add_mem (hf n) (hg n), ha.add hb⟩
  mul_mem' := by
    rintro a b ⟨f,hf,ha⟩ ⟨g,hg,hb⟩
    exact ⟨_, fun n => (S n).mul_mem (hf n) (hg n), ha.mul hb⟩

theorem limits_constant {S : ℕ → Subalgebra k R} {a : R} (ha : ∀ i, a ∈ S i) :
    a ∈ limits S := ⟨fun _ => a, ha, tendsto_const_nhds⟩

theorem Parameter.Compatible.limits_closed {M : Parameter k R} (hM : M.Compatible)
    (S : ℕ → Subalgebra k R) : IsClosed (limits S : Set R) := by
  apply isClosed_of_closure_subset
  intro a ha
  have H (n : ℕ) : ∃ f : ℕ → R, (∀ i, f i ∈ S i) ∧ ∃ N, ∀ i ≥ N, f i-a ∈ M.ball n := by
    obtain ⟨b, ⟨f,hf,hb⟩, h⟩ := hM.mem_closure.mp ha n
    refine ⟨f,hf,eventually_atTop.mp ?_⟩
    filter_upwards [hb.eventually (hM.near b n)] with i hi
    simpa only [sub_add_sub_cancel] using (M.ball n).add_mem hi h
  choose f hf N hN using H
  let j (i : ℕ) := Nat.findGreatest (fun n => N n ≤ i) i
  refine ⟨fun i => f (j i) i, fun i => hf _ _, ?_⟩
  rw [(hM a).tendsto_right_iff]
  intro n _
  filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (N n)] with i h₁ h₂
  have h₃ : n ≤ j i := Nat.le_findGreatest (P := fun r => N r ≤ i) h₁ h₂
  have h₄ : N (j i) ≤ i := Nat.findGreatest_spec (P := fun r => N r ≤ i) h₁ h₂
  exact M.ball_mono h₃ (hN (j i) i h₄)

/-- The subalgebra approximated to order one with an integral remainder. -/
def firstResidues (M : Parameter k R) (S : Subalgebra k R) : Subalgebra k R where
  carrier := {a | a ∈ M.O ∧ ∃ b ∈ S, ∃ r ∈ M.O, a = b + M.t*r}
  algebraMap_mem' c := ⟨M.O.algebraMap_mem c, _, S.algebraMap_mem c, 0, M.O.zero_mem, by simp⟩
  zero_mem' := ⟨M.O.zero_mem, 0, S.zero_mem, 0, M.O.zero_mem, by simp⟩
  one_mem' := ⟨M.O.one_mem, 1, S.one_mem, 0, M.O.zero_mem, by simp⟩
  add_mem' := by
    rintro a b ⟨ha,x,hx,r,hr,he⟩ ⟨hb,y,hy,s,hs,hf⟩
    exact ⟨M.O.add_mem ha hb, _, S.add_mem hx hy, _, M.O.add_mem hr hs, by rw [he,hf]; ring⟩
  mul_mem' := by
    rintro a b ⟨ha,x,hx,r,hr,he⟩ ⟨hb,y,hy,s,hs,hf⟩
    have hx' : x ∈ M.O := by
      rw [show x = a-M.t*r from eq_sub_of_add_eq he.symm]
      exact M.O.sub_mem ha (M.O.mul_mem M.integral hr)
    refine ⟨M.O.mul_mem ha hb, _, S.mul_mem hx hy, _,
      M.O.add_mem (M.O.mul_mem hx' hs) (M.O.mul_mem hr hb), ?_⟩
    rw [he,hf]
    ring

theorem Parameter.Compatible.eventually_first {M : Parameter k R} (hM : M.Compatible)
    {S : ℕ → Subalgebra k R} {a : R} (ha : a ∈ M.O) (h : a ∈ limits S) :
    ∀ᶠ i in atTop, a ∈ firstResidues M (S i) := by
  obtain ⟨f,hf,hf'⟩ := h
  filter_upwards [hf'.eventually (hM.near a 1)] with i hi
  obtain ⟨b,hb,he⟩ := hi
  refine ⟨ha,_,hf i,-b,M.O.neg_mem hb,?_⟩
  rw [pow_one] at he
  rw [mul_neg, ← he]
  ring

end KorasRussell.Approx
