module

public import KorasRussell.Transport.Predictor

/-!
# Recovering the missing coordinate

The difference between the observed scalar and its prediction is
rescaled on the punctured line. The first-order computation and the
error estimate together recover Y, after which the lower shear can be
undone using the retained entries.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable.Output

open Approx Jet Quadric Polynomial Filter Topology

variable {k A R : Type*} [Field k] [CharZero k] [CommRing A] [CommRing R]
  [Algebra k A] [Algebra k R] [TopologicalSpace R] [IsTopologicalRing R]
  {p : Surface R} {P : Powers} {M : Parameter k R} {L : Subalgebra k R}
  {N : Parameter k L} {q : Patch L} {r : Frame R[X]}
  {E : Evaluation k A R} {δ : A}

theorem difference_limit (h : Output L p P M.t M.s r) (H : Submodel M p.patch L N q)
    (hM : M.Compatible) :
    ∃ a : ℕ → R, (∀ i, a i ∈ obs M r i) ∧
      Tendsto (fun i => M.s^i * (eval (M.t^i) r.w - a i)) atTop (𝓝 (factor P M.t M.s*p.y)) := by
  let G := mult (M.t^P.e) (M.s^P.e) r.u
  let v := comparison p (M.t^P.j) (M.s^P.j) r
  let Δ := r.w - G*v
  obtain ⟨W, hw, hw'⟩ := h.predictor H hM
  have hc : dot Δ - factor P M.t M.s*p.y ∈ limits (obs M r) :=
    (h.obs_limits H hM).1 (h.dot_difference H.contains H.t_mem H.s_mem M.ts)
  obtain ⟨c,mc,hc⟩ := hc
  let a := fun i : ℕ => eval (M.t^i) G * W i + M.t^i*c i
  have ma (i) : a i ∈ obs M r i :=
    (obs M r i).add_mem ((obs M r i).mul_mem (mult_mem M P r i) (hw i))
      ((obs M r i).mul_mem ((obs M r i).pow_mem (obs_mem M r i).1 i) (mc i))
  refine ⟨a,ma,?_⟩
  have h₁ := linear_limit hM.tendsto_pow M.st Δ h.start_difference
  have h₂ := (Jet.limit hM.tendsto_pow G).mul hw'
  have he := (h₁.sub h₂).sub hc
  rw [mul_zero,sub_zero,sub_sub_cancel] at he
  apply he.congr'
  filter_upwards with i
  change M.s^i*eval (M.t^i) Δ - eval (M.t^i) G*(M.s^i*(W i-eval (M.t^i) v)) - c i = _
  rw [show Δ = r.w - G*v from rfl,eval_sub,eval_mul]
  unfold a
  linear_combination M.cancel i (c i)

omit [CharZero k] in
theorem shift_scaled (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (i : ℕ) {a : R} (ha : a ∈ obs M r i)
    (h : E.Reach δ (r.map (evalRingHom (M.t^i)))) :
    E.Reach δ {r.map (evalRingHom (M.t^i)) with w := M.s^i*(eval (M.t^i) r.w-a)} := by
  have he := h.shiftW (-a) (by
    intro S hS hd hx hv hu
    have H : Observes S M.t M.s (r.map (evalRingHom (M.t^i))) (eval (M.t^i) r.u) :=
      ⟨ht ▸ hS.t,hs ▸ hS.s,hd,hx,hv,hu⟩
    exact S.neg_mem (H.le hS.closed ha))
  have hh := (he.swap.scaleU_pow 0 i).swap
  rw [hs,pow_zero,one_mul] at hh
  rw [sub_eq_add_neg]
  exact hh

theorem reach_factor (h : Output L p P M.t M.s r) (H : Submodel M p.patch L N q)
    (hM : M.Compatible) (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (hr : ∀ᶠ i in atTop, E.Reach δ (r.map (evalRingHom (M.t^i)))) :
    E.Reach δ {p.patch.output P M.t M.s with u := p.z, w := factor P M.t M.s*p.y} := by
  obtain ⟨a, ha, hlim⟩ := h.difference_limit H hM
  let F (i : ℕ) := ({r.map (evalRingHom (M.t^i)) with
    w := M.s^i*(eval (M.t^i) r.w-a i)} : Frame R)
  have he : ∀ᶠ i in atTop, E.Reach δ (F i) :=
    hr.mono (fun i hi => shift_scaled ht hs i (ha i) hi)
  have hv : eval 0 r.v = (p.patch.output P M.t M.s).v := congrArg Frame.v h.start
  have hx : eval 0 r.x = (p.patch.output P M.t M.s).x := h.start_x
  apply Evaluation.reach_limit he
  refine Frame.tendsto ?_ ?_ ?_ ?_ hlim
  · have H' := Jet.limit hM.tendsto_pow r.d
    rw [h.start_d] at H'
    exact H'
  · have H' := Jet.limit hM.tendsto_pow r.x
    rw [hx] at H'
    exact H'
  · have H' := Jet.limit hM.tendsto_pow r.v
    rw [hv] at H'
    exact H'
  · have H' := Jet.limit hM.tendsto_pow r.u
    rw [h.start_u] at H'
    exact H'

omit [CharZero k] in
theorem unscale_factor (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (h : E.Reach δ {p.patch.output P M.t M.s with u := p.z, w := factor P M.t M.s*p.y}) :
    E.Reach δ {p.patch.output P M.t M.s with u := p.z, w := p.y} := by
  have hh := (h.swap.scaleU_pow (P.e*4) P.m).swap
  rw [ht,hs] at hh
  have hmul : (M.t^(P.e*4)*M.s^P.m) * (factor P M.t M.s*p.y) = p.y := by
    unfold factor
    rw [← mul_assoc, mul_comm (M.t^P.m), mul_mul_mul_comm, ← pow_mul, powers_unit M.ts,
      powers_unit M.st, one_mul, one_mul]
  convert hh using 1
  exact Frame.ext rfl rfl rfl rfl hmul.symm

omit [CharZero k] in
theorem remove_shear (hM : M.Compatible) (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (hy : p.y ∈ M.O)
    (h : E.Reach δ {p.patch.output P M.t M.s with u := p.z, w := p.y}) :
    E.Reach δ {p.destination (M.t^P.j) with u := p.z} := by
  let c := M.t^P.j
  let f := p.patch.shear (M.t^P.e) (M.s^P.e)
  let r := ({p.destination c with u := p.z} : Frame R)
  have hr : E.Reach δ (r.lower f) := h
  have he : E.Reach δ ((r.lower f).lower (-f)) := by
    apply hr.lower
    intro S hS hx hz hw
    have hT : M.t ∈ S := ht ▸ hS.t
    have hI : M.s ∈ S := hs ▸ hS.s
    have hc : c ∈ S := S.pow_mem hT _
    have hY : p.y ∈ S := hw
    have ha : -(c*p.y) ∈ M.ball 1 :=
      (M.ball 1).neg_mem (M.ball_mono P.hj ⟨p.y,hy,rfl⟩)
    have hX : p.x ∈ S := by
      apply hM.cancel_one_add hS.closed (S.neg_mem (S.mul_mem hc hY)) ha
      have h₁ : p.x-c*(1+p.x*p.y) ∈ S := hx
      convert S.add_mem h₁ hc using 1
      ring
    have hV : p.patch.v ∈ S := S.add_mem S.one_mem (S.mul_mem hX hY)
    exact S.neg_mem (S.mul_mem (S.mul_mem
      (S.sub_mem hz (S.mul_mem (S.natCast_mem 2) (S.pow_mem hT _)))
      (S.pow_mem (S.pow_mem hI _) _)) hV)
  rw [Frame.lower_inverse] at he
  exact he

end KorasRussell.Stable.Output
