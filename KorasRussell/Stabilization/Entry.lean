module

public import KorasRussell.Stabilization.Lifts

/-!
# Entry to the quadratic model

The input leaves one scalar free. The first open chart allows recovery
of the original coordinates and thus yields density. We write a lift
of the special value of y into the other scalar.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx Quadric MvPolynomial

variable (k : Type*) [Field k] (n : ℕ)

scoped instance laurentTopology : TopologicalSpace (Laurent k n) := (filtration k n).topology
scoped instance laurentTopologicalRing : IsTopologicalRing (Laurent k n) :=
  (filtration k n).topologicalRing

abbrev ev := specialization k n
abbrev ρ := incl k n

theorem real : Realization (ev k n) (T k n) (ρ k n) (filtration k n) := realization k n

def chartCoeff (j : ℕ) : OpenRing k n :=
  algebraMap k _ (2:k)⁻¹ * (ev k n).s ^ j

variable [CharZero k]

theorem chart_unit (j : ℕ) : 2 * (ev k n).t ^ j * chartCoeff k n j = 1 := by
  have hh : (2 : OpenRing k n) * algebraMap k _ (2:k)⁻¹ = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using
      congrArg (algebraMap k (OpenRing k n)) (mul_inv_cancel₀ (two_ne_zero (α := k)))
  rw [chartCoeff, mul_mul_mul_comm, hh, ← mul_pow, Evaluation.ts, one_pow, one_mul]

omit [CharZero k] in
theorem chart_mem (j : ℕ) (U : Subalgebra k (OpenRing k n))
    (_ : (ev k n).t ∈ U) (hs : (ev k n).s ∈ U) : chartCoeff k n j ∈ U :=
  U.mul_mem (U.algebraMap_mem _) (U.pow_mem hs j)

omit [CharZero k] in
theorem value_chart_mem (j : ℕ) {U : Subalgebra k (Laurent k n)}
    (hU : (ev k n).Fixed U) : (ev k n).f (chartCoeff k n j) ∈ U := by
  rw [chartCoeff, map_mul, map_pow, AlgHom.commutes]
  exact U.mul_mem (U.algebraMap_mem _) (U.pow_mem hU.s j)

omit [CharZero k] in
theorem value_start : (ev k n).value (start k n) =
    ⟨ρ k n (z₀ k n), ρ k n (x₀ k n), ρ k n (y₀ k n), 0, 0⟩ := by
  ext
  · change (ev k n).f (inc k n (C (KR.z k 2 n 2))) = _
    rw [inc_C]; exact specialization_C k n _
  · change (ev k n).f (inc k n (C (KR.x k 2 n 2))) = _
    rw [inc_C]; exact specialization_C k n _
  · change (ev k n).f (inc k n (C (KR.y k 2 n 2))) = _
    rw [inc_C]; exact specialization_C k n _
  · change (specialization k n).f (X 0) = 0
    rw [specialization_apply, eval_X, Pi.zero_apply, map_zero]
  · change (specialization k n).f (X 1) = 0
    rw [specialization_apply, eval_X, Pi.zero_apply, map_zero]

omit [CharZero k] in
theorem spans_start :
    Spans k (T k n) (⟨z₀ k n, x₀ k n, y₀ k n, 0, 0⟩ : Frame (Integral k n)) :=
  fun U ht hd hx hv _ => residue_generated k n U ht hx hv hd

theorem entry_ready (w : Integral k n) (hw : T k n ∣ w-y₀ k n) :
    Ready (ev k n) (T k n) (ρ k n) ((ev k n).t^n)
      (baseFrame (x₀ k n) (y₀ k n) (z₀ k n) w) := by
  let E := ev k n
  let c := chartCoeff k n n
  let r := E.value (start k n)
  have he : 2*E.t^n*c = 1 := chart_unit k n n
  have hs : (start k n).Russell (E.t^n) := start_russell k n
  have h₀ : E.Reach (E.t^n) (E.value ((start k n).chart c)) :=
    Evaluation.reachable (Frame.chart_quad he hs)
      ((start_generates k n).chart he hs (chart_mem k n n))
  have h₁ : E.Reach (E.t^n) (r.chart (E.f c)) := by
    change E.Reach _ (((start k n).chart c).map E.f.toRingHom) at h₀
    rw [Frame.map_chart] at h₀
    exact h₀
  have hv : r = ⟨ρ k n (z₀ k n), ρ k n (x₀ k n), ρ k n (y₀ k n), 0, 0⟩ :=
    value_start k n
  have h₃ : E.Reach (E.t^n) {r.chart (E.f c) with w := ρ k n w} := by
    apply h₁.replaceW
    intro U hU hd hx hlow hu
    have hc : (r.chart (E.f c)).Inside U :=
      ⟨hd,hx,hlow,hu, by rw [hv]; exact U.zero_mem⟩
    have hr := hc.unchart (show E.f c ∈ U from value_chart_mem k n n hU)
    have hunit : 2 * E.f (E.t^n) * E.f c = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using congrArg E.f he
    have hre : r.Russell (E.f (E.t^n)) := hs.map E.f.toRingHom
    rw [Frame.unchart_chart hunit hre] at hr
    rw [hv] at hr
    exact (real k n).full (spans_start k n) U hU hr.d hr.x hr.v (by simp)
  apply (real k n).ready (base_spans k n hw) (u := (r.chart (E.f c)).u)
  convert h₃ using 2
  rw [hv]
  ext <;> simp [baseFrame, Frame.chart, lower, Frame.map]

end KorasRussell.Stable
