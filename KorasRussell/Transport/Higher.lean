module

public import KorasRussell.Transport.Controls

/-! # A pole bound independent of the second-order coefficients -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Jet Polynomial Quadric

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
  {L : Subalgebra k R} {p : Surface R} {u w : R[X]}

theorem Pole.two {z : R} : Pole L z 0 2 := by
  rw [← map_ofNat (C : R →+* R[X]) 2]
  exact Pole.const (L.natCast_mem _)

theorem Pole.neg {n : ℕ} {z : R} (h : Pole L z n u) : Pole L z n (-u) := by
  intro i
  rw [coeff_neg,mul_neg]
  exact L.neg_mem (h _)

theorem Pole.pow_zero {z : R} (h : Pole L z 0 u) (n : ℕ) : Pole L z 0 (u^n) := by
  induction n with
  | zero => rw [_root_.pow_zero, ← map_one (C : R →+* R[X])]
            exact Pole.const L.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Pole.pair {z : R} {q : Frame R} (hz : z ∈ L) (hd : q.d ∈ L)
    (hx : q.x ∈ L) (hv : q.v ∈ L) (hu : Pole L z 1 u) (hw : Pole L z 0 w) :
    Pole L z 2 ((q.map C).pairing u w) := by
  unfold Frame.pairing
  exact ((hu.sq.left hv).add ((((Pole.two.mul (Pole.const hd)).mul hu).mul hw).mono hz
    (by decide))).sub ((hw.sq.left hx).mono hz (by decide))

theorem Pole.upper_entry {z : R} {q : Frame R} {b bi : R}
    (hz : z ∈ L) (hd : q.d ∈ L) (hx : q.x ∈ L) (hv : q.v ∈ L)
    (hb : b ∈ L) (hi : bi ∈ L) (hu : Pole L z 1 u) (hw : Pole L z 0 w) :
    Pole L z 8 (applyFirst q u w (parameterQ q b bi u w)).x := by
  have hp := Pole.pair hz hd hx hv hu hw
  have hQ : Pole L z 2 (invariantQ q b u w) := by
    rw [invariantQ_eq, ← map_pow]
    exact hp.add ((hu.left (L.pow_mem hb 2)).mono hz (by decide))
  have hl : Pole L z 2 (parameterQ q b bi u w) := by
    rw [parameterQ, neg_mul]
    exact (hQ.tail.left hi).neg
  have hh : Pole L z 1 (w * C q.x - u * C q.d) :=
    ((hw.mul (Pole.const hx)).mono hz (by decide)).sub (hu.mul (Pole.const hd))
  have h₂ : Pole L z 4 (2 * parameterQ q b bi u w * u * (w * C q.x - u * C q.d)) :=
    ((Pole.two.mul hl).mul hu).mul hh
  exact (((Pole.const hx).mono hz (by decide : 0 ≤ 8)).add (h₂.mono hz (by decide))).sub
    ((hl.sq.mul hu.sq).mul hp)

namespace Perturbation
variable {A b bi a ξ ζ r s : R}

theorem pole_error (h : Contains L p) (hA : A ∈ L) (hb : b ∈ L)
    (hi : bi ∈ L) (hξ : Simple L p ξ) (hζ : ζ ∈ L) (hr : r ∈ L) (hs : s ∈ L) :
    Pole L p.z 9 (error p A b bi ξ ζ r s) := by
  obtain ⟨hd,hx,hv⟩ := h.n_entries hA hb
  have hu := Pole.path_one h.z h.x hξ.z hr
  have hw := Pole.path_zero (z := p.z) h.z hζ hs
  have he := Pole.upper_entry h.z hd hx hv hb hi hu hw
  have e₁ : Pole L p.z 9 (path p.x ξ r * (first p A b bi ξ ζ r s).x) := hu.mul he
  exact (e₁.sub ((hu.sq.left hA).mono h.z (by decide))).sub
    ((hw.sq.mul (hw.sub (Pole.const hb)).sq).mono h.z (by decide))

/-- The extra contribution to the lower shear extends across the
missing divisor to first order. -/
theorem controlled_tail {κ : R} {n : ℕ} (hn : 12 ≤ n) (h : Contains L p)
    (hκ : κ ∈ L) (hζ : ζ ∈ L) {e : R[X]} (he : Pole L p.z 9 e) (s : R) :
    Controlled L p (C κ * path p.z ζ s ^ n * e.divX) := by
  have h₀ : p.z^n * eval 0 e.divX ∈ L := by
    rw [← coeff_zero_eq_eval_zero]
    exact he.tail.mono h.z (by omega) _
  have h₁ : p.z^(n-1) * eval 0 e.divX ∈ L := by
    rw [← coeff_zero_eq_eval_zero]
    exact he.tail.mono h.z (by omega) _
  have h₂ : p.z^n * dot e.divX ∈ L := he.tail.mono h.z (by omega) 1
  apply Controlled.path _ _ h
  · rw [eval_mul, eval_mul, eval_C, eval_pow, head_path, mul_assoc]
    exact L.mul_mem hκ h₀
  · rw [dot_mul, eval_mul, eval_C, eval_pow, head_path, dot_C_mul, dot_pow, head_path,
      dot_path]
    convert L.add_mem (L.mul_mem hκ h₂)
      (L.mul_mem (L.mul_mem (L.mul_mem hκ (L.natCast_mem n)) hζ) h₁) using 1
    ring

end Perturbation
end KorasRussell.Stable
