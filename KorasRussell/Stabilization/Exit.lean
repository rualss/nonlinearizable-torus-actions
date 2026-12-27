module

public import KorasRussell.Stabilization.Entry

/-!
# Returning to a genuine open isomorphism

After the last matrix change the chart inverse is continuous. The
conditions on the three named functions define a neighbourhood. A
single actual frame in that neighbourhood gives the required open step.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Filter Topology Approx Quadric

variable {k : Type*} [Field k] {n j : ℕ}

theorem eventually_reduce {X : Type*} [TopologicalSpace X] {f : X → Laurent k n}
    (hc : Continuous f) {p : X} {a b : Integral k n} (hp : f p = ρ k n a)
    (hab : T k n ∣ a-b) :
    ∀ᶠ q in 𝓝 p, f q - ρ k n b ∈ (filtration k n).ball 1 := by
  have ha : f p - ρ k n b ∈ (filtration k n).ball 1 := by
    obtain ⟨r, hr⟩ := hab
    refine ⟨ρ k n r, ⟨r, rfl⟩, ?_⟩
    rw [hp, ← map_sub, hr, map_mul, pow_one]
    rfl
  filter_upwards [hc.continuousAt.eventually ((real k n).compatible.near (f p) 1)] with q hq
  simpa only [sub_add_sub_cancel] using ((filtration k n).ball 1).add_mem hq ha

variable [CharZero k]

/-- At the target point one free scalar is chosen by the forward chart.
The other one need not have an integral value. -/
theorem finish (hn : 0 < n) {x y z w : Integral k n}
    (hx : T k n ∣ x-x₀ k n) (hy : T k n ∣ y-y₀ k n) (hz : T k n ∣ z-z₀ k n)
    (he : x+x^2*y+z^2 = -T k n ^ j)
    (h : Ready (ev k n) (T k n) (ρ k n) ((ev k n).t^j) (baseFrame x y z w)) :
    OpenStep k j n := by
  let E := ev k n
  let c := chartCoeff k n j
  let u := E.f c
  let a : Frame (Integral k n) := ⟨z,x,y,0,w⟩
  let b := a.map (ρ k n).toRingHom
  let q := b.chart u
  have hu : 2 * E.f (E.t^j) * u = 1 := by
    have H := congrArg E.f (chart_unit k n j)
    simp only [map_mul, map_one, map_ofNat] at H
    exact H
  have hb : b.Russell (E.f (E.t^j)) := by
    have hh : a.Russell (T k n ^ j) := he
    rw [map_pow, show E.f E.t = ρ k n (T k n) from specialization_param _ _, ← map_pow]
    exact hh.map _
  have hi : q.unchart u = b := Frame.unchart_chart hu hb
  have hq : E.Reach (E.t^j) q := by
    convert h.2 q.u using 2
    ext <;> simp [q,b,a,baseFrame,Frame.map,Frame.chart,lower]
  have hc : Continuous (fun r : Frame (Laurent k n) => r.unchart u) := by
    unfold Frame.unchart
    fun_prop
  have Hx := eventually_reduce (Frame.continuous_x.comp hc)
    (p := q) (a := x) (by change (q.unchart u).x = _; rw [hi]; rfl) hx
  have Hy := eventually_reduce (Frame.continuous_v.comp hc)
    (p := q) (a := y) (by change (q.unchart u).v = _; rw [hi]; rfl) hy
  have Hz := eventually_reduce (Frame.continuous_d.comp hc)
    (p := q) (a := z) (by change (q.unchart u).d = _; rw [hi]; rfl) hz
  obtain ⟨r, hr, hg, rx, ry, rz⟩ := hq.exactly (Hx.and (Hy.and Hz))
  have hr' : E.value (r.unchart c) = (E.value r).unchart u :=
    Frame.map_unchart _ _ _
  have hs : SectionValues (r.unchart c) := by
    refine ⟨atZero_of_ball k n hn _ _ ?_, atZero_of_ball k n hn _ _ ?_,
      atZero_of_ball k n hn _ _ ?_⟩
    · change (E.value (r.unchart c)).x - ρ k n (x₀ k n) ∈ _
      rw [hr']
      exact rx
    · change (E.value (r.unchart c)).v - ρ k n (y₀ k n) ∈ _
      rw [hr']
      exact ry
    · change (E.value (r.unchart c)).d - ρ k n (z₀ k n) ∈ _
      rw [hr']
      exact rz
  exact open_of_frame hn (Frame.unchart_russell (chart_unit k n j) hr)
    (hg.unchart (chart_unit k n j) hr (chart_mem k n j)) hs

end KorasRussell.Stable
