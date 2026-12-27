module

public import KorasRussell.Approximation.Limits

/-!
# First-order approximation by a moving quadratic equation

A target need not be an actual root. It is enough that its defect after
division by the perturbation tends to zero. At index i, twice i iterations
then suffice to recover its first-order behaviour. No uniform bound on the
degree of the resulting coordinate substitutions is required.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx.Parameter

open Filter Topology

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  {M : Parameter k R}

theorem ball_mul {x y : R} {n m : ℕ} (hx : x ∈ M.ball n) (hy : y ∈ M.ball m) :
    x*y ∈ M.ball (n+m) := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  exact ⟨_, M.O.mul_mem ha hb, by rw [pow_add]; ring⟩

theorem ball_div {x : R} {n m : ℕ} (hx : x ∈ M.ball (n+m)) :
    M.s^n*x ∈ M.ball m := by
  obtain ⟨a,ha,rfl⟩ := hx
  exact ⟨a, ha, by rw [pow_add, mul_assoc, M.cancel]⟩

theorem ball_div_iff {x : R} {n m : ℕ} :
    M.s^n*x ∈ M.ball m ↔ x ∈ M.ball (n+m) := by
  refine ⟨fun h => ?_, ball_div⟩
  have hh := ball_mul (show M.t^n ∈ M.ball n from ⟨1,M.O.one_mem,(mul_one _).symm⟩) h
  rwa [M.cancel'] at hh

theorem ball_gain {e a b : R} {m l : ℕ} (h : m < l)
    (he : e ∈ M.ball l) (ha : a ∈ M.ball 1) (hb : M.t^m*b ∈ M.O) :
    e*a-b*e^2 ∈ M.ball (l+1) := by
  apply (M.ball _).sub_mem (ball_mul he ha)
  have he' : e ∈ M.ball (m+1) := M.ball_mono h he
  have hb' : b*e ∈ M.ball 1 := by
    obtain ⟨r, hr, h'⟩ := he'
    refine ⟨_, M.O.mul_mem hb hr, ?_⟩
    rw [h', pow_succ]
    ring
  rw [sq, mul_left_comm]
  exact ball_mul he hb'

theorem finite_contraction (f : R → R) {v w a b : R} {m N : ℕ}
    (hN : m < N) (hw : w-v ∈ M.ball (m+1))
    (ha : a ∈ M.ball 1) (hb : M.t^m*b ∈ M.O)
    (hf : ∀ z, f z - f v = (z-v)*a - b*(z-v)^2) (hv : f v-v ∈ M.ball N)
    (j : ℕ) : f^[j] w - v ∈ M.ball (min N (m+1+j)) := by
  induction j with
  | zero => simpa [min_eq_right (show m+1 ≤ N from hN)]
  | succ j ih =>
    let l := min N (m+1+j)
    have h : m < l := by unfold l; omega
    have hg := ball_gain h ih ha hb
    rw [← hf] at hg
    rw [Function.iterate_succ_apply']
    have hh := (M.ball (min N (m+1+(j+1)))).add_mem
      (M.ball_mono (by omega) hg) (M.ball_mono (by omega) hv)
    rwa [sub_add_sub_cancel] at hh

variable [TopologicalSpace R]

theorem Compatible.eventually_ball (hM : M.Compatible)
    {x : ℕ → R} {a : R} (hx : Tendsto x atTop (𝓝 a)) {m : ℕ} (ha : a ∈ M.ball m) :
    ∀ᶠ i in atTop, x i ∈ M.ball m := by
  filter_upwards [hx.eventually (hM.near a m)] with i hi
  simpa only [sub_add_cancel] using (M.ball m).add_mem hi ha

variable [IsTopologicalRing R]

theorem Compatible.bounded (hM : M.Compatible)
    {x : ℕ → R} {a : R} (hx : Tendsto x atTop (𝓝 a)) :
    ∃ m : ℕ, ∀ᶠ i in atTop, M.t^m*x i ∈ M.O := by
  obtain ⟨m, hm⟩ := M.clear a
  refine ⟨m, ?_⟩
  simpa only [M.ball_zero] using hM.eventually_ball (hx.const_mul (M.t^m)) ((M.ball_zero _).mpr hm)

theorem Compatible.contraction (hM : M.Compatible)
    (F : ℕ → R → R) (v w a b : ℕ → R) {v₀ a₀ b₀ : R}
    (hv : Tendsto v atTop (𝓝 v₀)) (hw : Tendsto w atTop (𝓝 v₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hsmall : a₀ ∈ M.ball 1)
    (hf : ∀ i z, F i z - F i (v i) = (z-v i)*a i - b i*(z-v i)^2)
    (hr : Tendsto (fun i => M.s^i * (F i (v i)-v i)) atTop (𝓝 0)) :
    Tendsto (fun i => M.s^i * ((F i)^[2*i] (w i)-v i)) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := hM.bounded hb
  have he : Tendsto (fun i => w i-v i) atTop (𝓝 0) := by simpa using hw.sub hv
  rw [(hM 0).tendsto_right_iff]
  intro n _
  filter_upwards [hm, hM.eventually_ball ha hsmall, hM.eventually_ball he ((M.ball (m+1)).zero_mem),
    hM.eventually_ball hr ((M.ball n).zero_mem), eventually_ge_atTop (m+n+1)]
    with i hi hA hW hR hle
  rw [sub_zero, ball_div_iff]
  rw [ball_div_iff] at hR
  apply M.ball_mono _ (finite_contraction (F i) (by omega : m < i+n) hW hA hi (hf i) hR (2*i))
  omega

end KorasRussell.Approx.Parameter
