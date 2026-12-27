module

public import KorasRussell.Transport.Prediction
public import KorasRussell.Approximation.Implicit

/-!
# Prediction along the moving observations

The comparison path is only a target for approximation. The predicted
sequence itself lies at every index in the algebra of observations.
The first-order error tends to zero after division by the perturbation.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable.Output

open Approx Jet Quadric Polynomial Filter Topology

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R]
  {p : Surface R} {P : Powers} {M : Parameter k R} {L : Subalgebra k R}
  {N : Parameter k L} {q : Patch L} {r : Frame R[X]}

/-- The algebra of the four observed entries at a single index. -/
def obs (M : Parameter k R) (r : Frame R[X]) (i : ℕ) :=
  observations k M.t M.s (r.map (evalRingHom (M.t^i))) (eval (M.t^i) r.u)

omit [CharZero k] in
theorem obs_mem (M : Parameter k R) (r : Frame R[X]) (i : ℕ) :
    Observes (obs M r i) M.t M.s (r.map (evalRingHom (M.t^i))) (eval (M.t^i) r.u) :=
  observed _ _ _ _ _

omit [CharZero k] in
theorem mult_mem (M : Parameter k R) (P : Powers) (r : Frame R[X]) (i : ℕ) :
    eval (M.t^i) (mult (M.t^P.e) (M.s^P.e) r.u) ∈ obs M r i := by
  obtain ⟨ht,hs,-,-,-,hu⟩ := obs_mem M r i
  rw [mult,eval_mul,eval_pow,eval_sub,eval_C,eval_C]
  exact (obs M r i).mul_mem ((obs M r i).pow_mem
    ((obs M r i).sub_mem hu ((obs M r i).pow_mem ht _)) _)
    ((obs M r i).pow_mem ((obs M r i).pow_mem hs _) _)

omit [CharZero k] in
theorem linear_mem (M : Parameter k R) (P : Powers) (r : Frame R[X]) (i : ℕ) :
    eval (M.t^i) (linear (M.t^P.e) (M.s^P.e) (M.t^P.j) r) ∈ obs M r i := by
  obtain ⟨ht,-,-,hx,-,-⟩ := obs_mem M r i
  rw [linear,eval_add,eval_C,eval_mul]
  exact (obs M r i).add_mem ((obs M r i).pow_mem ht _)
    ((obs M r i).mul_mem (mult_mem M P r i) hx)

theorem obs_limits (h : Output L p P M.t M.s r) (H : Submodel M p.patch L N q)
    (hM : M.Compatible) :
    L ≤ limits (obs M r) ∧ ∃ α ∈ L, ∃ β ∈ L, α*(p.patch.obstruction P M.t M.s)^2 +
      β*p.patch.slope (M.t^P.j)-1 ∈ M.ball 1 := by
  let R' (i : ℕ) := ({r.map (evalRingHom (M.t^i)) with u := 0, w := 0} : Frame R)
  have hr : Tendsto R' atTop (𝓝 (p.patch.output P M.t M.s)) := by
    have H₀ (a : R[X]) := Jet.limit hM.tendsto_pow a
    have hv : eval 0 r.v = (p.patch.output P M.t M.s).v := congrArg Frame.v h.start
    refine Frame.tendsto ?_ ?_ ?_ ?_ ?_
    · rw [← h.start_d]
      exact H₀ _
    · change Tendsto _ _ (𝓝 (p.patch.target (M.t^P.j)).x)
      rw [← h.start_x]
      exact H₀ _
    · rw [← hv]
      exact H₀ _
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
  have hz := Jet.limit hM.tendsto_pow r.u
  rw [h.start_u] at hz
  exact H.output_limits hM P hr hz _ (fun i => obs_mem M r i)

theorem predictor (h : Output L p P M.t M.s r) (H : Submodel M p.patch L N q)
    (hM : M.Compatible) :
    ∃ W : ℕ → R, (∀ i, W i ∈ obs M r i) ∧
      Tendsto (fun i => M.s^i * (W i - eval (M.t^i)
        (comparison p (M.t^P.j) (M.s^P.j) r))) atTop (𝓝 0) := by
  let S := obs M r
  let b := M.t^P.e
  let bi := M.s^P.e
  let c := M.t^P.j
  let ci := M.s^P.j
  let v := comparison p c ci r
  let E := linear b bi c r
  let a := linearDefect p b bi c ci r
  let d := quadDefect p c ci r
  obtain ⟨hL, α, hα, β, hβ, he⟩ := h.obs_limits H hM
  have he₁ : dot a ∈ L := h.dot_linearDefect H.contains H.t_mem H.s_mem M.ts
  have he₂ : dot d ∈ L := h.dot_quadDefect H.s_mem M.ts H.contains
  have hx := Jet.limit hM.tendsto_pow r.x
  have hv := Jet.limit hM.tendsto_pow v
  have hE := Jet.limit hM.tendsto_pow E
  rw [h.start_x] at hx
  rw [show eval 0 v = _ from h.start_comparison] at hv
  rw [show eval 0 E = _ from h.start_linear] at hE
  refine predict hM S (c := c) (d := fun i => eval (M.t^i) r.d)
    (z := fun i => eval (M.t^i) r.u)
    (fun i => (obs_mem M r i).1) (fun i => (S i).pow_mem (obs_mem M r i).1 _)
    (linear_mem M P r) (fun i => (obs_mem M r i).2.2.1)
    (fun i => (obs_mem M r i).2.2.2.1) (fun i => (obs_mem M r i).2.2.2.2.2)
    (hL hα) (hL hβ) (hL H.contains.v) (hL he₁) (hL he₂) hE hx hv he ?_ ?_
  · have hh := linear_limit hM.tendsto_pow M.st a (h.start_linearDefect M.ts)
    change Tendsto (fun i => M.s^i*(eval (M.t^i) E*(eval (M.t^i) E*eval (M.t^i) v+
      eval (M.t^i) r.d*eval (M.t^i) r.u))) atTop _
    simpa only [a,linearDefect,E,v,eval_mul,eval_add] using hh
  · have hh := linear_limit hM.tendsto_pow M.st d h.start_quadDefect
    simpa only [d,quadDefect,v,eval_mul,eval_add,eval_pow,eval_C,Frame.map,coe_evalRingHom] using hh

end KorasRussell.Stable.Output
