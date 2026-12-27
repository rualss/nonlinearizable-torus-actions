module

public import KorasRussell.Approximation.Contraction
public import Mathlib.Tactic.LinearCombination

/-!
# Prediction using two observed relations

The coefficients of an almost-inverse and of the two first-order
defects need only be limits of observations. Correcting their linear
combination before iterating avoids choosing a root in a moving ring.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx
open Filter Topology

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  [TopologicalSpace R] [IsTopologicalRing R] {M : Parameter k R}

/-- The linear relation is multiplied by its own coefficient E. -/
def update (t a b c E d x z e w : R) :=
  w - (a * (E * (E*w + d*z)) + b * (c*w^2+x*w+z^2)) + t*e

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem update_sub (t a b c E d x z e w v : R) :
    update t a b c E d x z e w - update t a b c E d x z e v =
      (w-v)*(1-(a*E^2+b*(2*c*v+x))) - b*c*(w-v)^2 := by
  unfold update
  ring

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem update_mem {S : Subalgebra k R} {t a b c E d x z e w : R}
    (ht : t ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hE : E ∈ S)
    (hd : d ∈ S) (hx : x ∈ S) (hz : z ∈ S) (he : e ∈ S) (hw : w ∈ S) :
    update t a b c E d x z e w ∈ S := by
  unfold update
  repeat' first
    | assumption
    | apply S.add_mem
    | apply S.mul_mem
    | apply S.sub_mem
    | apply S.pow_mem

theorem predict (hM : M.Compatible) (S : ℕ → Subalgebra k R)
    {α β c E₀ X₀ V r s : R} {E d x z v : ℕ → R}
    (ht : ∀ i, M.t ∈ S i) (hc : ∀ i, c ∈ S i)
    (hE : ∀ i, E i ∈ S i) (hd : ∀ i, d i ∈ S i)
    (hx : ∀ i, x i ∈ S i) (hz : ∀ i, z i ∈ S i)
    (hα : α ∈ limits S) (hβ : β ∈ limits S) (hV : V ∈ limits S)
    (hr : r ∈ limits S) (hs : s ∈ limits S)
    (he : Tendsto E atTop (𝓝 E₀)) (hu : Tendsto x atTop (𝓝 X₀))
    (hv : Tendsto v atTop (𝓝 V))
    (hsmall : α*E₀^2 + β*(2*c*V+X₀)-1 ∈ M.ball 1)
    (h₁ : Tendsto (fun i => M.s^i * (E i*(E i*v i+d i*z i))) atTop (𝓝 r))
    (h₂ : Tendsto (fun i => M.s^i * (c*v i^2+x i*v i+z i^2)) atTop (𝓝 s)) :
    ∃ W : ℕ → R, (∀ i, W i ∈ S i) ∧ Tendsto (fun i => M.s^i * (W i-v i)) atTop (𝓝 0) := by
  have hc' : α*r+β*s ∈ limits S :=
    (limits S).add_mem ((limits S).mul_mem hα hr) ((limits S).mul_mem hβ hs)
  obtain ⟨a,ma,ha⟩ := hα
  obtain ⟨b,mb,hb⟩ := hβ
  obtain ⟨w,mw,hw⟩ := hV
  obtain ⟨e,me,hc'⟩ := hc'
  let F (i : ℕ) := update (M.t^i) (a i) (b i) c (E i) (d i) (x i) (z i) (e i)
  have mem (i n : ℕ) : (F i)^[n] (w i) ∈ S i := by
    induction n with
    | zero => exact mw i
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact update_mem ((S i).pow_mem (ht i) _) (ma i) (mb i) (hc i) (hE i)
        (hd i) (hx i) (hz i) (me i) ih
  have had := (tendsto_const_nhds (x := (1:R))).sub
    ((ha.mul (he.pow 2)).add (hb.mul ((hv.const_mul (2*c)).add hu)))
  have hb' := hb.mul_const c
  have hs' : 1-(α*E₀^2 + β*(2*c*V+X₀)) ∈ M.ball 1 := by
    simpa only [neg_sub] using (M.ball 1).neg_mem hsmall
  refine ⟨_, fun i => mem i (2*i), hM.contraction F v w _ _ hv hw had hb' hs'
    (fun _ _ => update_sub _ _ _ _ _ _ _ _ _ _ _) ?_⟩
  have hh := hc'.sub ((ha.mul h₁).add (hb.mul h₂))
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards with i
  have hcancel := M.cancel i (e i)
  unfold F update
  linear_combination -hcancel

end KorasRussell.Approx
