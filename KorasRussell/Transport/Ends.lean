module

public import KorasRussell.Transport.Shifts
public import KorasRussell.Stabilization.Exit

/-!
# The two ends of the matrix path

The first end is attained by operating on the given threefold. Reaching
the other end with the named second scalar suffices to obtain the
open transition with its three prescribed reductions.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Quadric Approx

variable {R : Type*} [CommRing R]

def Surface.source (p : Surface R) (A b : R) : Frame R :=
  {p.patch.N A b 1 with u := p.y}

def Surface.destination (p : Surface R) (c : R) : Frame R :=
  {p.patch.target c with w := p.y}

variable {k : Type*} [Field k] [CharZero k] {n j m e : ℕ}

theorem unit_two (k : Type*) [Field k] [CharZero k] (R : Type*) [CommRing R] [Algebra k R] :
    IsUnit (2 : R) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := k))).map (algebraMap k R)

theorem input (hm : 0 < m) (he : 0 < e) (hpow : n = m + 2*e)
    (p : Surface (Integral k n))
    (hz : p.z = z₀ k n) (hx : T k n ∣ p.x-x₀ k n) (hy : T k n ∣ p.y-y₀ k n) :
    let q := p.map (ρ k n).toRingHom
    ∀ w : Laurent k n, (ev k n).Reach ((ev k n).t ^ n)
      {q.source ((ev k n).f (ev k n).t ^ m) ((ev k n).f (ev k n).t ^ e) with w := w} := by
  have := henselian k n
  let a := T k n^m
  let b := T k n^e
  let r := ({p.patch.N a b 1 with w := p.y} : Frame (Integral k n))
  have hr : r.Quad (T k n^n) := by
    have hh : T k n^n = a*b^2 := by
      change T k n ^ n = T k n ^ m * (T k n ^ e)^2
      rw [← pow_mul, ← pow_add, Nat.mul_comm e 2, ← hpow]
    rw [hh]
    exact p.patch.N_quad _ _ _
  let π := Ideal.Quotient.mk (Ideal.span {T k n})
  have hx' : π p.x = π (x₀ k n) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hx)
  have hy' : π p.y = π (y₀ k n) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hy)
  have ha : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self _ hm.ne'))
  have hb : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr (dvd_pow_self _ he.ne'))
  have hdiv (x : Integral k n) : T k n ∣ x ↔ π x = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  have hready : Ready (ev k n) (T k n) (ρ k n) ((ev k n).t^n) r := by
    apply (entry_ready k n p.y hy).move (real k n) (unit_two k _) (baseQuad (original k n)) hr p.y
    · rw [hdiv]
      simp [baseFrame, r, Patch.N, Surface.patch, ha, hb, hx', hy']
    · rw [hdiv]
      simp [baseFrame, r, Patch.N, Surface.patch, ha, hb, hx', hy']
    · rw [hdiv]
      simp [baseFrame, r, Patch.N, hz, Surface.patch, ha, hb]
    · rfl
  intro q w
  have ho := (hready.2 w).swap
  convert ho using 1
  have hv : (ev k n).f (ev k n).t = ρ k n (T k n) := specialization_param _ _
  ext <;> simp [q, Surface.source, Surface.map, Surface.patch, Patch.N, Frame.map, r,
    a, b, hv, map_ofNat]

theorem output (hn : 0 < n) (hj : 0 < j) (p : Surface (Integral k n))
    (hz : p.z = z₀ k n) (hx : T k n ∣ p.x-x₀ k n) (hy : T k n ∣ p.y-y₀ k n)
    {u : Laurent k n} (ho : (ev k n).Reach ((ev k n).t ^ j)
      {(p.map (ρ k n).toRingHom).destination ((ev k n).f (ev k n).t ^ j) with u := u}) :
    OpenStep k j n := by
  have := henselian k n
  let c := T k n ^ j
  have hc : T k n ∣ c := dvd_pow_self _ hj.ne'
  obtain ⟨x, y, he, hx', hy'⟩ := lift_to k n hn c hc
  let r := p.destination c
  have hr : r.Quad c := p.patch.target_quad c
  have hs : Spans k (T k n) r := by
    apply (lift_spans k n hz hx hy).congr
    · change T k n ∣ p.z-(p.z-c*p.patch.h)
      rw [sub_sub_cancel]
      exact hc.mul_right _
    · change T k n ∣ p.x-(p.x-c*p.patch.v)
      rw [sub_sub_cancel]
      exact hc.mul_right _
    · change T k n ∣ p.patch.v-(p.patch.v-c*p.patch.j)
      rw [sub_sub_cancel]
      exact hc.mul_right _
    · change T k n ∣ p.y-p.y
      simp
  have hready : Ready (ev k n) (T k n) (ρ k n) ((ev k n).t^j) r := by
    apply (real k n).ready hs (u := u)
    convert ho using 2
    have hv : (ev k n).f (ev k n).t = ρ k n (T k n) := specialization_param _ _
    ext <;> simp [r, Surface.destination, Surface.map, Surface.patch, Patch.target, Frame.map, c, hv]
  let π := Ideal.Quotient.mk (Ideal.span {T k n})
  have hcomp {a b d : Integral k n} (ha : T k n ∣ a-d) (hb : T k n ∣ b-d) :
      π a = π b := Ideal.Quotient.eq.mpr
    (Ideal.mem_span_singleton.mpr (Gluing.dvd_sub_trans ha (dvd_sub_comm.mp hb)))
  have ht : π c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hc)
  have hdiv (a : Integral k n) : T k n ∣ a ↔ π a = 0 :=
    Ideal.mem_span_singleton.symm.trans Ideal.Quotient.eq_zero_iff_mem.symm
  apply finish hn hx' hy' (by simp) he (w := p.y)
  apply hready.move (real k n) (unit_two k _) hr (baseQuad he) p.y
  · rw [hdiv]
    simp [r, Surface.destination, Patch.target, Surface.patch, baseFrame, ht, hcomp hx hx']
  · rw [hdiv]
    simp [r, Surface.destination, Patch.target, Surface.patch, baseFrame, ht, hcomp hx hx',
      hcomp hy hy']
  · rw [hdiv]
    simp [r, Surface.destination, Patch.target, Surface.patch, baseFrame, ht, hz]
  · rfl

end KorasRussell.Stable
