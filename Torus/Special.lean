module

public import Torus.Local

/-!
# The exceptional fibre x = 0

Instead of invoking Gauss's lemma we clear powers of y in the substitution
u = −z²/y, then cancel them by primality of y. Here z and u in the
*source* polynomial ring stand for v and w.
-/

@[expose] public section

noncomputable section
namespace Torus.Local

open MvPolynomial Weight

def ε : B →ₐ[ℂ] B := aeval ![0,y,z,u]
@[simp] theorem εx : ε x = 0 := aeval_X _ _
@[simp] theorem εy : ε y = y := aeval_X _ _
@[simp] theorem εz : ε z = z := aeval_X _ _
@[simp] theorem εu : ε u = u := aeval_X _ _

theorem mod_x (q : B) : x ∣ q - ε q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, AlgHom.commutes, sub_self]; exact dvd_zero _
  | add a b ha hb =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a i ha =>
    rw [map_mul]
    fin_cases i
    · change x ∣ a*x-ε a*ε x
      rw [εx, mul_zero, sub_zero]
      exact dvd_mul_left _ _
    · change x ∣ a*y-ε a*ε y
      rw [εy, ← sub_mul]
      exact dvd_mul_of_dvd_left ha _
    · change x ∣ a*z-ε a*ε z
      rw [εz, ← sub_mul]
      exact dvd_mul_of_dvd_left ha _
    · change x ∣ a*u-ε a*ε u
      rw [εu, ← sub_mul]
      exact dvd_mul_of_dvd_left ha _

def specialWeight : Fin 4 → ℤ := ![-1,0,0,0]

theorem special_low (q : B) : Below specialWeight q 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => exact below_hom (isWeightedHomogeneous_C _ _)
  | add _ _ h k => exact h.add k
  | mul_X a i h =>
    exact (h.mul (below_hom (isWeightedHomogeneous_X _ _ i))).mono (by
      fin_cases i <;> decide)

theorem special_piece (q : B) : piece specialWeight 0 q = ε q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    rw [← algebraMap_eq, AlgHom.commutes]
    exact (isWeightedHomogeneous_C specialWeight c).weightedHomogeneousComponent_same
  | add _ _ h k => rw [map_add, map_add, h, k]
  | mul_X a i h =>
    rw [piece_mul (isWeightedHomogeneous_X _ _ i), map_mul]
    fin_cases i
    · change piece specialWeight 1 a*x = ε a*ε x
      rw [special_low a 1 (by decide), εx, zero_mul, mul_zero]
    · change piece specialWeight 0 a*y = ε a*ε y
      rw [h,εy]
    · change piece specialWeight 0 a*z = ε a*ε z
      rw [h,εz]
    · change piece specialWeight 0 a*u = ε a*ε u
      rw [h,εu]

private def Remainder (ρ : B →ₐ[ℂ] K) (q : B) : Prop :=
  ∃ (k : ℕ) (b : B), p ∣ y^k * ε q - b ∧ ι b = ι y^k * ρ q

private theorem remainder_mul {ρ : B →ₐ[ℂ] K} {q r : B}
    (hq : Remainder ρ q) (hr : Remainder ρ r) : Remainder ρ (q*r) := by
  obtain ⟨i,a,ha,ha'⟩ := hq
  obtain ⟨j,b,hb,hb'⟩ := hr
  refine ⟨i+j,a*b,?_,?_⟩
  · rw [pow_add, map_mul, mul_mul_mul_comm]
    convert dvd_add (dvd_mul_of_dvd_left ha (y^j * ε r)) (dvd_mul_of_dvd_right hb a) using 1
    ring
  · rw [map_mul, map_mul, ha', hb', pow_add, mul_mul_mul_comm]

private theorem remainder_add {ρ : B →ₐ[ℂ] K} {q r : B}
    (hq : Remainder ρ q) (hr : Remainder ρ r) : Remainder ρ (q+r) := by
  obtain ⟨i,a,ha,ha'⟩ := hq
  obtain ⟨j,b,hb,hb'⟩ := hr
  refine ⟨i+j,y^j*a+y^i*b,?_,?_⟩
  · rw [map_add]
    convert dvd_add (dvd_mul_of_dvd_left ha (y^j)) (dvd_mul_of_dvd_left hb (y^i)) using 1
    ring
  · rw [map_add, map_mul, map_mul, map_pow, map_pow, ha', hb', map_add]
    ring

private theorem remainder (ρ : B →ₐ[ℂ] K) (hx : ρ x = 0) (hy : ρ y = ι y)
    (hz : ρ z = ι z) (hu : ι y * ρ u = -(ι z)^2) (q : B) : Remainder ρ q := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,C c,?_,?_⟩ <;> rw [← algebraMap_eq] <;> simp
  | add _ _ h k => exact remainder_add h k
  | mul_X q i h =>
    apply remainder_mul h
    fin_cases i
    · change Remainder ρ x
      exact ⟨0,0, by simp, by simp [hx]⟩
    · change Remainder ρ y
      exact ⟨0,y, by simp, by simp [hy]⟩
    · change Remainder ρ z
      exact ⟨0,z, by simp, by simp [hz]⟩
    · change Remainder ρ u
      exact ⟨1,-z^2, by simp [p], by simp [hu]⟩

private theorem cancel_y {a : B} (n : ℕ) (h : p ∣ y^n * a) : p ∣ a := by
  have hn : ¬y ∣ p := by
    intro hy
    have hz : y ∣ z^2 := by
      have hh := dvd_sub hy (dvd_mul_right y u)
      simpa [p] using hh
    have hp : Prime y := prime_X
    exact (by decide : (1:Fin 4) ≠ 2) (X_dvd_X.mp (hp.dvd_of_dvd_pow hz))
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨d,hd⟩ := h
    rw [pow_succ', mul_assoc] at hd
    have hp : Prime y := prime_X
    have hy : y ∣ p*d := by rw [← hd]; exact dvd_mul_right _ _
    obtain ⟨b,rfl⟩ := (hp.dvd_or_dvd hy).resolve_left hn
    rw [mul_left_comm p] at hd
    exact ih ⟨b, mul_left_cancel₀ yn hd⟩

/-- Kernel of specialization on the exceptional fibre, in the coordinates
of the source. This direction is the one needed for the LND obstruction. -/
theorem fibre_relation {e : ℕ} (he : 0 < e) {q : B} (hq : ε (σ e q) = 0) :
    p ∣ ε q := by
  let g : B →ₐ[ℂ] K := aeval ![0,ι y,0,ι z / ι y^3]
  let ρ := g.comp (ε.comp (σ e))
  have gy : g y = ι y := aeval_X _ _
  have gz : g z = 0 := aeval_X _ _
  have gu : g u = ι z / ι y^3 := aeval_X _ _
  have ny := (map_ne_zero_iff ι ι_inj).mpr yn
  have hp : g (ε p) = ι z / ι y ^ 2 := by
    simp [p, gy, gz, gu]
    field_simp
  have rx : ρ x = 0 := by simp [ρ]
  have ry : ρ y = ι y := by simp [ρ,gy]
  have rz : ρ z = ι z := by
    simp only [ρ, AlgHom.comp_apply, σz, v, map_add, map_mul, map_pow, εx, εy, hp,
      gy, zero_pow he.ne', zero_mul, zero_add]
    field_simp
  have ru : ι y * ρ u = -(ι z)^2 := by
    have h := congrArg (g.comp ε) (relation e)
    have hz' : (g.comp ε) (v e) = ι z := by rw [← σz]; exact rz
    have hu' : (g.comp ε) (w e) = ρ u := by rw [← σu]; rfl
    rw [map_add, map_mul, map_pow, map_mul, map_pow, hz', hu'] at h
    simp only [AlgHom.comp_apply, εx, map_zero, zero_pow (show 2*e ≠ 0 by omega),
      zero_mul, εy, gy] at h
    exact eq_neg_of_add_eq_zero_left h
  obtain ⟨n,b,hb,hb'⟩ := remainder ρ rx ry rz ru q
  have hn : ρ q = 0 := by simp [ρ,hq]
  have h0 : b = 0 := ι_inj (by rw [hb', hn, mul_zero, map_zero])
  rw [h0, sub_zero] at hb
  exact cancel_y _ hb

end Torus.Local
