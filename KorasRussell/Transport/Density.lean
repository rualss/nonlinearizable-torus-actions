module

public import KorasRussell.Transport.Powers

/-!
# Perturbation stability and transfer of density

The input perturbation stays in the smaller ring. On the output side
the varying observations need only converge in the full localized
completion. The conclusions reflect this distinction.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Quadric Approx Filter Topology

variable {k D : Type*} [Field k] [CharZero k] [CommRing D] [Algebra k D]
    [TopologicalSpace D] [IsTopologicalRing D] {M : Parameter k D}
    {p : Patch D} {L : Subalgebra k D} {N : Parameter k L} {q : Patch L}

theorem input_stable (hp : IntegralPatch M p) (hM : M.Compatible)
    (P : Powers) {z : ℕ → D} (hz : Tendsto z atTop (𝓝 p.z))
    (S : ℕ → Subalgebra k D) (hS : ∀ i, IsClosed (S i : Set D))
    (h : ∀ i, Observes (S i) M.t M.s (p.input P M.t) (z i)) :
    ∀ᶠ i in atTop, ∀ a : D, a ∈ S i := by
  apply hp.eventually_dense hM S hS (fun i => (h i).1) (fun i => (h i).2.1)
  have ht := limits_constant (S := S) (fun i => (h i).1)
  have hs := limits_constant (S := S) (fun i => (h i).2.1)
  exact input_density hM hp (positive_power M P.hm) (positive_power M P.he)
    (powers_unit M.ts P.e) (hM.limits_closed _) ht hs ((limits S).pow_mem ht _)
    ((limits S).pow_mem ht _) ((limits S).pow_mem hs _)
    (limits_constant fun i => (h i).2.2.1) (limits_constant fun i => (h i).2.2.2.1)
    (limits_constant fun i => (h i).2.2.2.2.1) ⟨z,fun i => (h i).2.2.2.2.2,hz⟩

def vary (t a b z : D) (i : ℕ) := z+t^i*a+(t^i)^2*b

omit [CharZero k] in
theorem vary_limit (hM : M.Compatible) (a b z : D) :
    Tendsto (vary M.t a b z) atTop (𝓝 z) := by
  unfold vary
  have h := hM.tendsto_pow
  simpa only [zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero] using
    (tendsto_const_nhds (x := z) |>.add (h.mul_const a) |>.add ((h.pow 2).mul_const b))

namespace Submodel

omit [CharZero k] [IsTopologicalRing D] [TopologicalSpace D] in
theorem map_input (H : Submodel M p L N q) (P : Powers) :
    (q.input P N.t).map L.val.toRingHom = p.input P M.t := by
  rw [Patch.map_input,H.eq]
  exact congrArg (p.input P) H.t

omit [CharZero k] [IsTopologicalRing D] [TopologicalSpace D] in
theorem map_output (H : Submodel M p L N q) (P : Powers) :
    (q.output P N.t N.s).map L.val.toRingHom = p.output P M.t M.s := by
  rw [Patch.map_output,H.eq]
  change p.output P (N.t:D) (N.s:D) = _
  rw [H.t,H.s]

omit [CharZero k] [IsTopologicalRing D] [TopologicalSpace D] in
theorem comap_observes (H : Submodel M p L N q) (S : Subalgebra k D)
    {r : Frame L} {r' : Frame D} (hr : r.map L.val.toRingHom = r')
    {z : L} {z' : D} (hz : (z:D) = z')
    (h : Observes S M.t M.s r' z') :
    Observes (S.comap L.val) N.t N.s r z := by
  rw [← H.t, ← H.s, ← hr, ← hz] at h
  exact h

theorem input_eventually (H : Submodel M p L N q) (hM : M.Compatible)
    (P : Powers) {a b : D} (ha : a ∈ L) (hb : b ∈ L) :
    ∀ᶠ i in atTop, ∀ S : Subalgebra k D, IsClosed (S : Set D) →
      Observes S M.t M.s (p.input P M.t) (vary M.t a b p.z i) → L ≤ S := by
  let _ := N.topology
  have _ := N.topologicalRing
  let Z := vary N.t (⟨a,ha⟩ : L) (⟨b,hb⟩ : L) q.z
  let U := fun i => observations k M.t M.s (p.input P M.t) (vary M.t a b p.z i)
  let S := fun i => (U i).comap L.val
  have hs (i) : IsClosed (S i : Set L) :=
    (observations_closed _ _ _ _ _).preimage (H.continuous hM)
  have hobs (i) : Observes (S i) N.t N.s (q.input P N.t) (Z i) := by
    refine H.comap_observes (U i) (H.map_input P) ?_ (observed _ _ _ _ _)
    have hq : (q.z:D) = p.z := congrArg Patch.z H.eq
    simp [Z,vary,H.t,hq]
  have h := input_stable H.span N.compatible P
    (show Tendsto Z atTop (𝓝 q.z) from vary_limit N.compatible _ _ _) S hs hobs
  filter_upwards [h] with i hi
  intro V hV hv x hx
  exact hv.le hV (hi ⟨x,hx⟩)

omit [IsTopologicalRing D] in
theorem output (H : Submodel M p L N q) (hM : M.Compatible) (P : Powers)
    (S : Subalgebra k D) (hc : IsClosed (S : Set D))
    (h : Observes S M.t M.s (p.output P M.t M.s) p.z) :
    L ≤ S ∧ ∃ α ∈ L, ∃ β ∈ L, α*(p.obstruction P M.t M.s)^2 +
      β*p.slope (M.t^P.j)-1 ∈ M.ball 1 := by
  let _ := N.topology
  let U := S.comap L.val
  have hu : IsClosed (U : Set L) := hc.preimage (H.continuous hM)
  obtain ⟨ht,hs,hd,hx,hv,hz⟩ := H.comap_observes S (H.map_output P)
    (z := q.z) (congrArg Patch.z H.eq) h
  obtain ⟨hfull,α,β,hgood⟩ := output_density N.compatible H.span
    (positive_power N P.hm) (positive_power N P.hj)
    (powers_unit N.ts P.e) (powers_unit N.ts P.j) (P.ac N.t) hu ht hs
    (U.pow_mem ht _) (U.pow_mem ht _) (U.pow_mem hs _) (U.pow_mem ht _)
    (U.pow_mem hs _) hd hx hv hz
  refine ⟨fun x hx' => hfull ⟨x,hx'⟩, α, α.property, β, β.property, ?_⟩
  have hv := H.map_ball hgood
  have h₁ : (q.x:D) = p.x := congrArg Patch.x H.eq
  have h₂ : (q.z:D) = p.z := congrArg Patch.z H.eq
  have h₃ : (q.v:D) = p.v := congrArg Patch.v H.eq
  simpa only [Patch.obstruction, Patch.conductor, Patch.slope, Patch.multiplier, Patch.target,
    Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow,
    Subalgebra.coe_one, show ((2 : L) : D) = (2 : D) from map_ofNat L.val 2, H.t, H.s, h₁, h₂, h₃] using hv

theorem output_limits (H : Submodel M p L N q) (hM : M.Compatible) (P : Powers)
    {r : ℕ → Frame D} (hr : Tendsto r atTop (𝓝 (p.output P M.t M.s)))
    {z : ℕ → D} (hz : Tendsto z atTop (𝓝 p.z))
    (S : ℕ → Subalgebra k D) (hs : ∀ i, Observes (S i) M.t M.s (r i) (z i)) :
    L ≤ limits S ∧ ∃ α ∈ L, ∃ β ∈ L, α*(p.obstruction P M.t M.s)^2 +
      β*p.slope (M.t^P.j)-1 ∈ M.ball 1 := by
  apply H.output hM P (limits S) (hM.limits_closed S)
  exact ⟨limits_constant (fun i => (hs i).1), limits_constant (fun i => (hs i).2.1),
    ⟨_, fun i => (hs i).2.2.1, (Frame.continuous_d.tendsto _).comp hr⟩,
    ⟨_, fun i => (hs i).2.2.2.1, (Frame.continuous_x.tendsto _).comp hr⟩,
    ⟨_, fun i => (hs i).2.2.2.2.1, (Frame.continuous_v.tendsto _).comp hr⟩,
    ⟨z,fun i => (hs i).2.2.2.2.2,hz⟩⟩

end Submodel
end KorasRussell.Stable
