module

public import Torus.Example.Table
public import Torus.Orbits

/-! # The four free coordinates in the example e = 3 -/

@[expose] public section
noncomputable section
namespace Torus.Jet.Example
open MvPolynomial Double

variable {R : Type} [CommRing R] [Algebra ℂ R]

def adjust (x t z : R) : R :=
  x*(algebraMap ℂ R (9/4)*z^4 - algebraMap ℂ R (1/2)*t^2)

theorem at_y_zero (d : Double 3 R) (hy : d.y = 0) :
    coordinates chart d = ⟨d.x,d.t,d.z,d.u + adjust d.x d.t d.z⟩ := by
  have h := coordinates_graph chart d
  have hz : (coordinates chart d).Z = d.z := by simpa [hy] using h.z
  have hr : d.value r = 0 := by simp [value,hy]
  have hq : d.value chart.Q₁ =
      algebraMap ℂ R (1/4)*(d.z^2)^2 - algebraMap ℂ R (1/2)*d.t^2 := by
    obtain ⟨w,hw⟩ := second
    have H := congrArg d.value hw
    rw [map_sub,map_mul _ r,hr,zero_mul,sub_eq_zero] at H
    rw [H]
    simp [value,p,ev,hy,a,b]
  apply Four.ext h.x _ hz _
  · obtain ⟨w,hw⟩ := chart.based.first
    have H := congrArg d.value hw
    rw [map_sub,map_mul,hr,zero_mul,sub_eq_zero] at H
    exact h.T.trans (H.trans (ev_a _ _ _))
  · have hc : algebraMap ℂ R (9/4) = algebraMap ℂ R (1/4)+2 := by
      rw [show (9/4:ℂ) = 1/4+2 by norm_num,map_add,map_ofNat]
    rw [h.u,correction,hq,hz,L,p,hy,adjust,hc]
    ring

theorem inverse_at_y_zero (q : Four R) (hq : q.T^2 = q.x^4*q.Z) :
    (coordinates (e := 3) chart).symm q =
      ⟨q.x,0,q.Z,q.U - adjust q.x q.T q.Z,q.T,by
        rw [branch_eq]; simpa using hq⟩ := by
  apply (coordinates chart).injective
  rw [Equiv.apply_symm_apply,at_y_zero _ rfl]
  simp

/-- This particular table gives a member of the family in dimension four. -/
theorem example_action :
    (Double.action (e := 3) chart 0).Effective ∧
    (Double.action (e := 3) chart 0).ComplexityThree ∧
    (∃! q, (Double.action (e := 3) chart 0).Fixed q) ∧
    ¬ (Double.action (e := 3) chart 0).Linearizable :=
  ⟨effective _ (by decide) _,(generically_free _ (by decide) _).complexity,
    fixed _ _,nonlinear (by decide) _ _⟩

end Torus.Jet.Example
