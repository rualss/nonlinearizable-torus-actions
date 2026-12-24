module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Polynomial shears over ℂ[r]

Work in the universal polynomial ring, so the resulting change of variables
can be evaluated even in algebras with zero divisors. We interpolate the
individual monomials of a correction. This avoids having to assume in
advance that the error is homogeneous.
-/

@[expose] public section

noncomputable section
namespace Torus.Jet

open MvPolynomial

/-- The parameter and the two moving coordinates, in that order. -/
abbrev P := MvPolynomial (Fin 3) ℂ
def r : P := X 0
def a : P := X 1
def b : P := X 2

def ev {R : Type*} [CommRing R] [Algebra ℂ R] (s t p : R) : P →ₐ[ℂ] R :=
  aeval ![s, t, p]

variable {R : Type*} [CommRing R] [Algebra ℂ R]

@[simp] theorem ev_r (s t p : R) : ev s t p r = s := by simp [ev, r]
@[simp] theorem ev_a (s t p : R) : ev s t p a = t := by simp [ev, a]
@[simp] theorem ev_b (s t p : R) : ev s t p b = p := by simp [ev, b]

theorem ext {f g : P →ₐ[ℂ] R} (hr : f r = g r) (ha : f a = g a)
    (hb : f b = g b) : f = g := by
  apply algHom_ext
  intro i
  fin_cases i
  · exact hr
  · exact ha
  · exact hb

theorem map_ev {S : Type*} [CommRing S] [Algebra ℂ S] (f : R →ₐ[ℂ] S)
    (s t p : R) (w : P) : f (ev s t p w) = ev (f s) (f t) (f p) w := by
  have h : f.comp (ev s t p) = ev (f s) (f t) (f p) :=
    ext (by simp) (by simp) (by simp)
  exact DFunLike.congr_fun h w

def delta (j n : ℕ) (c d : ℂ) : P :=
  r ^ j * (d • (b + c • a) ^ n)

def step (j n : ℕ) (c d : ℂ) : P →ₐ[ℂ] P :=
  ev r (a + delta j n c d) (b - c • delta j n c d)

theorem step_inverse (j n : ℕ) (c d : ℂ) :
    (step j n c d).comp (step j n c (-d)) = AlgHom.id ℂ P := by
  have h : step j n c d (b + c • a) = b + c • a := by
    simp [step, smul_add]
  have hd : step j n c d (delta j n c (-d)) = -delta j n c d := by
    have hr : step j n c d r = r := by simp [step]
    simp [delta, h, hr]
  apply ext
  · simp [step]
  · simp only [AlgHom.comp_apply, step, ev_a, map_add, AlgHom.id_apply]
    rw [show ev r (a + delta j n c d) (b - c • delta j n c d)
      (delta j n c (-d)) = _ from hd]
    simp
  · change step j n c d (step j n c (-d) b) = b
    rw [show step j n c (-d) b = b - c • delta j n c (-d) by simp [step],
      map_sub, map_smul, hd]
    simp [step]

/-- An elementary shear, with its polynomial inverse. -/
def shear (j n : ℕ) (c d : ℂ) : P ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom (step j n c d) (step j n c (-d))
    (step_inverse j n c d) (by simpa using step_inverse j n c (-d))

/-- The Vandermonde argument, phrased in terms of an arbitrary subspace. -/
theorem powers_span (W : Submodule ℂ R) (u v : R) (m n : ℕ)
    (hw : ∀ c : ℂ, (v + c • u) ^ (m+n) ∈ W) :
    u ^ m * v ^ n ∈ W := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  intro φ hφ
  let f : Fin (m+n+1) → ℂ := fun i => i.val
  let w : Fin (m+n+1) → ℂ :=
    fun i => ((m+n).choose i : ℂ) * φ (u ^ (i : ℕ) * v ^ (m+n-i.val))
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext (Nat.cast_injective (R := ℂ) h)
  have he : w = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero hf
    intro j
    have hv := (Submodule.mem_dualAnnihilator φ).mp hφ _ (hw (f j))
    rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range, map_sum] at hv
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hv
    dsimp [w]
    conv_rhs => rw [smul_pow, smul_mul_assoc, mul_comm _ (Nat.cast _), ← nsmul_eq_mul,
      map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul]
    ring
  have hx := congrFun he ⟨m, by omega⟩
  have hn : ((m+n).choose m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  simpa [w, hn] using hx

/-- The parameter is fixed and both coordinates reduce to the identity modulo it. -/
structure Based (φ : P ≃ₐ[ℂ] P) : Prop where
  fixed : φ r = r
  first : r ∣ φ a - a
  second : r ∣ φ b - b

/-- Corrections achievable in the first component at order j.
Quantifying over the starting chart makes addition into composition. -/
private def corrections (j : ℕ) : Submodule ℂ P where
  carrier := {g | ∀ (d : ℂ) (φ : P ≃ₐ[ℂ] P), Based φ →
    ∃ ψ : P ≃ₐ[ℂ] P, Based ψ ∧
      r ^ (j+1) ∣ ψ a - φ a - r ^ j * (d • g)}
  zero_mem' := by
    intro d φ h
    exact ⟨φ, h, by simp⟩
  add_mem' := by
    intro u v hu hv d φ h
    obtain ⟨ψ, hψ, h₁⟩ := hu d φ h
    obtain ⟨χ, hχ, h₂⟩ := hv d ψ hψ
    refine ⟨χ, hχ, ?_⟩
    convert dvd_add h₁ h₂ using 1
    rw [smul_add]
    ring
  smul_mem' := by
    intro s u hu d φ h
    simpa only [smul_smul] using hu (d*s) φ h

private theorem powers_mem (j : ℕ) (hj : 0 < j) (c : ℂ) (n : ℕ) :
    (b + c • a) ^ n ∈ corrections j := by
  intro d φ h
  let ψ := (shear j n c d).trans φ
  let L := φ b + c • φ a
  have ha : ψ a = φ a + r ^ j * (d • L ^ n) := by
    simp [ψ, shear, step, delta, h.fixed, L]
  have hb : ψ b = φ b - c • (r ^ j * (d • L ^ n)) := by
    simp [ψ, shear, step, delta, h.fixed, L]
  have hd : r ∣ r ^ j * (d • L ^ n) := dvd_mul_of_dvd_left (dvd_pow_self r hj.ne') _
  refine ⟨ψ, ⟨by simp [ψ, shear, step, h.fixed], ?_, ?_⟩, ?_⟩
  · rw [ha, add_sub_right_comm]
    exact dvd_add h.first hd
  · rw [hb, sub_right_comm, Algebra.smul_def]
    exact dvd_sub h.second (dvd_mul_of_dvd_right hd _)
  · have hl : r ∣ L - (b + c • a) := by
      dsimp [L]
      rw [add_sub_add_comm, ← smul_sub, Algebra.smul_def]
      exact dvd_add h.second (dvd_mul_of_dvd_right h.first _)
    have hpow := hl.trans (sub_dvd_pow_sub_pow _ _ n)
    rw [ha, add_sub_cancel_left, ← mul_sub, ← smul_sub, Algebra.smul_def, pow_succ]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hpow _)

private theorem arbitrary_mem (j : ℕ) (hj : 0 < j) (g : P) :
    g ∈ corrections j := by
  suffices ∀ m n : ℕ, g * a ^ m * b ^ n ∈ corrections j by simpa using this 0 0
  induction g using MvPolynomial.induction_on with
  | C d =>
    intro m n
    rw [mul_assoc, ← algebraMap_eq, ← Algebra.smul_def]
    exact (corrections j).smul_mem _ (powers_span _ a b m n fun c => powers_mem j hj c _)
  | add g h hg hh =>
    intro m n
    simp only [add_mul]
    exact (corrections j).add_mem (hg m n) (hh m n)
  | mul_X g i hg =>
    intro m n
    fin_cases i
    · change g * r * a ^ m * b ^ n ∈ corrections j
      intro d φ h
      refine ⟨φ, h, ?_⟩
      rw [sub_self, zero_sub, dvd_neg, pow_succ, Algebra.smul_def]
      apply mul_dvd_mul (dvd_refl _)
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left r g) _) _) _
    · change g * a * a ^ m * b ^ n ∈ corrections j
      simpa only [pow_succ', mul_assoc] using hg (m+1) n
    · change g * b * a ^ m * b ^ n ∈ corrections j
      rw [mul_right_comm g b, mul_assoc, ← pow_succ']
      exact hg m (n+1)

/-- Any prescribed first component equal to a modulo r can be approximated. -/
theorem approximate (k : ℕ) (g : P) (h : r ∣ g - a) :
    ∃ φ : P ≃ₐ[ℂ] P, Based φ ∧ r ^ (k+1) ∣ g - φ a := by
  induction k with
  | zero =>
    exact ⟨AlgEquiv.refl, ⟨rfl, by simp, by simp⟩, by simpa using h⟩
  | succ k ih =>
    obtain ⟨φ, hφ, w, hw⟩ := ih
    obtain ⟨ψ, hψ, hstep⟩ := arbitrary_mem (k+1) (by omega) w 1 φ hφ
    refine ⟨ψ, hψ, ?_⟩
    rw [one_smul, ← hw, sub_sub_sub_cancel_right] at hstep
    exact (dvd_neg.mp (by simpa using hstep : r ^ (k+1+1) ∣ -(g - ψ a)))

/-- Newton's recursion for the inverse square root, in the polynomial ring.
It determines exactly the same jet as the truncated binomial series. -/
theorem inverse_sqrt (k : ℕ) :
    ∃ u : P, r ∣ u - 1 ∧ r ^ (k+1) ∣ (1+r*b)*u^2 - 1 := by
  induction k with
  | zero => exact ⟨1, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨u, hu, he⟩ := ih
    let D := (1+r*b)*u^2 - 1
    let c : P := C ((2:ℂ)⁻¹)
    have hc : 2*c = 1 := by
      simpa only [map_mul, map_one, map_ofNat, c] using congrArg (C (σ := Fin 3)) (mul_inv_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0))
    have hd : r ∣ D := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) he
    refine ⟨u * (1-c*D), ?_, ?_⟩
    · rw [mul_one_sub, sub_right_comm]
      exact dvd_sub hu (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd _) _)
    · have hD : (1+r*b)*u^2 = 1+D := by dsimp [D]; ring
      rw [mul_pow, ← mul_assoc, hD]
      have hsq : r ^ (k+1+1) ∣ D^2 := by
        rw [pow_succ, sq]
        exact mul_dvd_mul he hd
      convert dvd_mul_of_dvd_left hsq (c^2-2*c+c^2*D) using 1
      linear_combination -D * hc

/-- The two error polynomials used in the coordinate formulas. -/
structure Chart (k : ℕ) where
  φ : P ≃ₐ[ℂ] P
  based : Based φ
  H : P
  Q₁ : P
  first : (1+r*b)*(φ a)^2 = a^2 + r^(k+1)*H
  second : φ b = b + r*Q₁

/-- Lemma 1. No restriction on k, including the trivial order zero. -/
theorem chart_exists (k : ℕ) : Nonempty (Chart k) := by
  obtain ⟨u, hu, he⟩ := inverse_sqrt k
  obtain ⟨φ, hφ, hd⟩ := approximate k (a*u) (by
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right hu _)
  have he' : r ^ (k+1) ∣ (1+r*b)*(φ a)^2 - a^2 := by
    have h := hd.trans (sub_dvd_pow_sub_pow _ _ 2)
    convert dvd_sub (dvd_mul_of_dvd_left he (a^2)) (dvd_mul_of_dvd_right h (1+r*b)) using 1
    ring
  obtain ⟨H, hH⟩ := he'
  obtain ⟨Q, hQ⟩ := hφ.second
  exact ⟨⟨φ, hφ, H, Q, by rw [← hH]; ring, by rw [← hQ]; ring⟩⟩

end Torus.Jet
