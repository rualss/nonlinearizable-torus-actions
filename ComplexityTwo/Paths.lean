module

public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
A variant of §§4–5. For a surjection f : A → B, use the normal core of the
image of SL₂(A). Proving membership in that core suffices for an actual lift.
The homotopy argument applies to a localization A[1/Δ] where f(Δ) = 1.
-/
@[expose] public section

namespace ComplexityTwo.Rows
noncomputable section
open Matrix Polynomial

abbrev SL (R : Type*) [CommRing R] := Matrix.SpecialLinearGroup (Fin 2) R
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

variable {A B S : Type*} [CommRing A] [CommRing B] [CommRing S]

abbrev sl (f : A →+* B) : SL A →* SL B := Matrix.SpecialLinearGroup.map f

theorem sl_apply (f : A →+* B) (M : SL A) :
    (sl f M).val = f.mapMatrix M.val := rfl

theorem sl_entry (f : A →+* B) (M : SL A) (i j) :
    sl f M i j = f (M i j) := rfl

theorem sl_comp (f : A →+* B) (g : B →+* S) (M : SL A) :
    sl g (sl f M) = sl (g.comp f) M := rfl

abbrev projection (f : A →+* B) := QuotientGroup.mk' (sl f).range.normalCore

theorem lift_of_projection_eq (f : A →+* B) {U V : SL B}
    (h : projection f U = projection f V) :
    ∃ P : SL A, U * sl f P = V := by
  have he : projection f (U⁻¹ * V) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  have hc := (QuotientGroup.eq_one_iff (N := (sl f).range.normalCore)
    (U⁻¹ * V)).mp he
  obtain ⟨P, hp⟩ := (sl f).range.normalCore_le hc
  exact ⟨P, by rw [hp, mul_inv_cancel_left]⟩

/-- Order control for each polynomial, including the additional factor d
which is needed for conjugation by an arbitrary lifted matrix. -/
theorem clear_entry (Δ d : A) [Algebra A S] [IsLocalization.Away Δ S] (p : S[X]) :
    let i := algebraMap A S
    ∃ k : ℕ, ∀ n ≥ k, ∃ a : A,
      Polynomial.eval (i (d * Δ ^ n)) p = Polynomial.eval 0 p + i (d * a) := by
  intro i
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨k, hk⟩ := hp
    obtain ⟨l, hl⟩ := hq
    refine ⟨max k l, fun n hn => ?_⟩
    obtain ⟨a, ha⟩ := hk n (le_trans (le_max_left _ _) hn)
    obtain ⟨b, hb⟩ := hl n (le_trans (le_max_right _ _) hn)
    refine ⟨a + b, ?_⟩
    rw [eval_add, eval_add, ha, hb, mul_add, map_add]
    ac_rfl
  | monomial j b =>
    cases j with
    | zero => exact ⟨0, fun n _ => ⟨0, by simp⟩⟩
    | succ j =>
      obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj Δ b
      refine ⟨k, fun n hn => ?_⟩
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
      refine ⟨a * Δ ^ l * (d * Δ ^ (k + l)) ^ j, ?_⟩
      have hb : b * i Δ ^ k = i a := ha
      rw [eval_monomial, eval_monomial, zero_pow (Nat.succ_ne_zero _), mul_zero,
        zero_add, pow_succ]
      simp only [map_mul, map_pow, pow_add]
      rw [← hb]
      ring

/-- Clear all four entries at once, using one evaluation point. -/
theorem clear_path (Δ d : A) [Algebra A S] [IsLocalization.Away Δ S] (H : SL S[X])
    (h0 : sl (evalRingHom 0) H = 1) :
    let i := algebraMap A S
    ∃ n : ℕ, ∃ Z : Mat A,
      (sl (evalRingHom (i (d * Δ ^ n))) H).val = i.mapMatrix (1 + d • Z) := by
  intro i
  choose k hk using (fun ij : Fin 2 × Fin 2 => clear_entry Δ d (H ij.1 ij.2))
  obtain ⟨n, hn⟩ := (Set.finite_range k).bddAbove
  choose a ha using (fun j l => hk (j,l) n (hn (Set.mem_range_self _)))
  refine ⟨n, Matrix.of a, ?_⟩
  rw [map_add, map_one]
  ext j l
  have he : eval 0 (H j l) = (1 : Mat S) j l :=
    congrArg (fun M : SL S => M j l) h0
  change eval (i (d * Δ ^ n)) (H j l) = (1 : Mat S) j l + i (d * a j l)
  exact (ha j l).trans (by rw [he])

/-- Determinant trick in the free ring, without inverting det D. -/
theorem conjugate_det (D Z : Mat A) :
    (1 + D * Z * D.adjugate).det = (1 + D.det • Z).det := by
  rw [Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.smul_mul, one_mul]

theorem conjugate_lift (f : A →+* B) (D Z : Mat A) (Y U : SL B)
    (hD : f.mapMatrix D = Y.val) (hZ : f.mapMatrix (1 + D.det • Z) = U.val)
    (hdet : (1 + D.det • Z).det = 1) :
    ∃ P : SL A, sl f P = Y * U * Y⁻¹ := by
  have hd : f D.det = 1 := by rw [RingHom.map_det, hD]; exact Y.property
  have hz : f.mapMatrix (D.det • Z) = f.mapMatrix Z := by
    ext j l
    change f (D.det * Z j l) = f (Z j l)
    rw [map_mul, hd, one_mul]
  rw [map_add, map_one, hz] at hZ
  let P : SL A := ⟨1 + D * Z * D.adjugate, (conjugate_det D Z).trans hdet⟩
  refine ⟨P, Subtype.ext ?_⟩
  rw [sl_apply, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, ← hZ]
  change f.mapMatrix (1 + D * Z * D.adjugate) = _
  rw [map_add, map_one, map_mul, map_mul, RingHom.map_adjugate, hD, mul_add, mul_one,
    add_mul, Matrix.mul_adjugate, Y.property, one_smul]

variable (f : A →+* B)

/-- An actual lift of every conjugate of the endpoint, not just of the endpoint. -/
theorem based_path [IsDomain A] (hf : Function.Surjective f)
    (Δ : A) (hΔ : Δ ≠ 0) (h1 : f Δ = 1)
    [Algebra A S] [IsLocalization.Away Δ S] (g : S →+* B)
    (hg : ∀ a, g (algebraMap A S a) = f a)
    (H : SL S[X]) (h0 : sl (evalRingHom 0) H = 1) :
    projection f (sl g (sl (evalRingHom 1) H)) = 1 := by
  apply (QuotientGroup.eq_one_iff (N := (sl f).range.normalCore) _).mpr
  intro Y
  choose D' hD' using (fun i j => hf (Y i j))
  let D : Mat A := Matrix.of D'
  have hD : f.mapMatrix D = Y.val := Matrix.ext (fun i j => hD' i j)
  have hd : f D.det = 1 := by rw [RingHom.map_det, hD]; exact Y.property
  let i := algebraMap A S
  obtain ⟨n, Z, hz⟩ := clear_path Δ D.det H h0
  let t := i (D.det * Δ ^ n)
  have ht : g t = 1 := by
    change g (algebraMap A S _) = _
    rw [hg, map_mul, map_pow, hd, h1, one_pow, one_mul]
  have hdet : (1 + D.det • Z).det = 1 := by
    apply IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hΔ)
    rw [RingHom.map_det, ← hz, map_one]
    exact (sl (evalRingHom t) H).property
  apply MonoidHom.mem_range.mpr
  apply conjugate_lift f D Z _ _ hD _ hdet
  have he : g.mapMatrix (i.mapMatrix (1 + D.det • Z)) =
      f.mapMatrix (1 + D.det • Z) := Matrix.ext (fun _ _ => hg _)
  rw [← he, ← hz]
  ext j l
  change g (eval t (H j l)) = g (eval 1 (H j l))
  rw [← eval₂_at_apply, ← eval₂_at_apply, ht, map_one]

/-- Endpoints of an arbitrary path after substitution. -/
theorem path [IsDomain A] (hf : Function.Surjective f)
    (Δ : A) (hΔ : Δ ≠ 0) (h1 : f Δ = 1)
    [Algebra A S] [IsLocalization.Away Δ S] (g : S →+* B)
    (hg : ∀ a, g (algebraMap A S a) = f a) (H : SL S[X]) :
    projection f (sl g (sl (evalRingHom 1) H)) =
    projection f (sl g (sl (evalRingHom 0) H)) := by
  have hc (t : S) (M : SL S) : sl (evalRingHom t) (sl C M) = M := by
    ext j k
    exact eval_C
  let M := sl (evalRingHom 0) H
  have h0 : sl (evalRingHom 0) (H * (sl C M)⁻¹) = 1 := by
    rw [map_mul, map_inv, hc]; exact mul_inv_cancel _
  have hp := based_path f hf Δ hΔ h1 g hg _ h0
  rw [map_mul, map_inv, hc, map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at hp
  exact hp

/-- Lift an arbitrary determinant-one matrix after inverting a single
element of A that specializes to one. -/
theorem lift_matrix [Nontrivial B] (hf : Function.Surjective f) (M : SL B) :
    ∃ Δ : A, Δ ≠ 0 ∧ f Δ = 1 ∧
      ∃ (g : Localization.Away Δ →+* B) (G : SL (Localization.Away Δ)),
        (∀ a, g (algebraMap A (Localization.Away Δ) a) = f a) ∧ sl g G = M := by
  obtain ⟨a, ha⟩ := hf (M 0 0)
  obtain ⟨b, hb⟩ := hf (M 0 1)
  obtain ⟨c, hc⟩ := hf (M 1 0)
  obtain ⟨d, hd⟩ := hf (M 1 1)
  let Δ := a * d - b * c
  have h1 : f Δ = 1 := by
    simp only [Δ, map_sub, map_mul, ha, hb, hc, hd]
    exact (Matrix.det_fin_two M.val).symm.trans M.property
  have hΔ : Δ ≠ 0 := fun h => zero_ne_one ((map_zero f).symm.trans ((congrArg f h.symm).trans h1))
  let S := Localization.Away Δ
  let i := algebraMap A S
  have hu : IsUnit (f Δ) := h1.symm ▸ isUnit_one
  let g : S →+* B := IsLocalization.Away.lift Δ hu
  have hg (a : A) : g (i a) = f a := IsLocalization.Away.lift_eq _ _ _
  obtain ⟨u, hdu⟩ := isUnit_iff_exists_inv.mp (IsLocalization.Away.algebraMap_isUnit Δ (S := S))
  have hi : g u = 1 := by
    have hh := congrArg g hdu
    change g (i Δ * u) = g 1 at hh
    rwa [map_mul, hg, h1, one_mul, map_one] at hh
  have he : (!![i a, i b; i c * u, i d * u]).det = 1 := by
    rw [Matrix.det_fin_two_of, ← mul_assoc, ← mul_assoc, ← sub_mul, ← map_mul, ← map_mul,
      ← map_sub]
    exact hdu
  refine ⟨Δ, hΔ, h1, g, ⟨_, he⟩, hg, ?_⟩
  apply Subtype.ext
  apply Matrix.ext
  rintro (j : Fin 2) (l : Fin 2)
  change g ((!![i a, i b; i c * u, i d * u]) j l) = _
  fin_cases j <;> fin_cases l <;> simp [hg, hi, ha, hb, hc, hd]

end
end ComplexityTwo.Rows
