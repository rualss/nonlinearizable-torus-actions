module

public import KorasRussell.Stabilization.Global
public import KorasRussell.Quadrics.Chart

/-!
# Coordinates on the punctured line

We localize the actual coordinate ring at the class of t and then adjoin
the two independent variables. The starting frame generates this algebra
even when tested against subalgebras that are not finitely generated.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open MvPolynomial Gluing Quadric

abbrev Puncture (k : Type*) [CommRing k] (n : ℕ) :=
  Localization.Away (KR.t k 2 n 2)
abbrev OpenRing (k : Type*) [CommRing k] (n : ℕ) :=
  Poly 2 (Puncture k n)

variable (k : Type*) [CommRing k] (n : ℕ)

def ι : Base k n →ₐ[k] Puncture k n := IsScalarTower.toAlgHom k _ _

def inc : Double k n →ₐ[k] OpenRing k n := mapAlgHom (ι k n)

def param : Puncture k n := ι k n (KR.t k 2 n 2)

def invParam : Puncture k n := IsLocalization.Away.invSelf (KR.t k 2 n 2)

theorem param_unit : param k n * invParam k n = 1 :=
  IsLocalization.Away.mul_invSelf _

theorem param_unit_C : (C (param k n) : OpenRing k n) * C (invParam k n) = 1 := by
  rw [← map_mul, param_unit, map_one]

@[simp] theorem inc_C (a : Base k n) : inc k n (C a) = C (ι k n a) :=
  MvPolynomial.map_C _ _

@[simp] theorem inc_X (i : Fin 2) : inc k n (X i) = X i :=
  MvPolynomial.map_X _ _

@[simp] theorem inc_t : inc k n (t k n) = C (param k n) := inc_C _ _ _

theorem inc_injective (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    Function.Injective (inc K n) := by
  have := Bases.domain_kr K 2 n 2 (by decide)
  have ht := isRegular_iff_ne_zero.mp (KR.t_regular_of_pos K 2 n 2 hn)
  have hi : Function.Injective (ι K n) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  exact MvPolynomial.map_injective (ι K n).toRingHom hi

/-- Natural hypersurface point with independent free entries. -/
def start : Frame (OpenRing k n) :=
  ⟨inc k n (xyz k n 2), inc k n (xyz k n 0), inc k n (xyz k n 1), X 0, X 1⟩

theorem start_russell : (start k n).Russell (C (param k n) ^ n) := by
  have h := congrArg (inc k n) (rel k n)
  rw [map_add, map_add, map_add, map_mul, map_pow, map_pow, map_pow, inc_t, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Clearing a denominator for a single localized coefficient. -/
theorem clear_coefficient (b : Puncture k n) :
    ∃ (l : ℕ) (a : Base k n), ι k n a = param k n ^ l * b := by
  obtain ⟨l, a, ha⟩ := IsLocalization.Away.surj (KR.t k 2 n 2) b
  exact ⟨l, a, (mul_comm _ _).trans ha |>.symm⟩

theorem clear_polynomial (p : OpenRing k n) :
    ∃ (l : ℕ) (a : Double k n), inc k n a = C (param k n) ^ l * p := by
  let U := reached (t k n) (inc k n).toRingHom
  have ht : (inc k n).toRingHom (t k n) = C (param k n) := inc_t k n
  rw [← ht]
  change p ∈ U
  induction p using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨l, a, ha⟩ := clear_coefficient k n b
    refine ⟨l, C a, ?_⟩
    change inc k n (C a) = inc k n (t k n) ^ l * C b
    rw [inc_t, inc_C, ha, map_mul, map_pow]
  | add p q hp hq => exact U.add_mem hp hq
  | mul_X p i hp =>
    apply U.mul_mem hp
    exact ⟨0, X i, by rw [pow_zero, one_mul]; exact inc_X _ _ _⟩

theorem start_generates :
    (start k n).Generates k (C (param k n)) (C (invParam k n)) := by
  intro U ht hs hP p
  have hu (i : Fin 2) : inc k n (X i) ∈ U := by
    rw [inc_X]
    fin_cases i
    · exact hP.u
    · exact hP.w
  have hxyz (i : Fin 3) : inc k n (xyz k n i) ∈ U := by
    fin_cases i
    · exact hP.x
    · exact hP.v
    · exact hP.d
  have ha (a : Double k n) : inc k n a ∈ U :=
    generated k n (inc k n).toRingHom U.toSubring
      (fun c => by
        change inc k n (algebraMap k _ c) ∈ U
        rw [(inc k n).commutes]
        exact U.algebraMap_mem _) hxyz (by rw [← inc_t] at ht; exact ht) hu a
  obtain ⟨l, a, h⟩ := clear_polynomial k n p
  have H := U.mul_mem (U.pow_mem hs l) (ha a)
  rwa [h, ← mul_assoc, ← mul_pow, mul_comm (C (invParam k n)), param_unit_C, one_pow, one_mul] at H

/-- The subalgebra reached by clearing powers of the marked element. -/
def cleared {A R : Type*} [CommRing A] [CommRing R] [Algebra k A] [Algebra k R]
    (x : A) (f : A →ₐ[k] R) : Subalgebra k R where
  __ := (reached x f.toRingHom).toSubsemiring
  algebraMap_mem' c := by
    rw [← f.commutes]
    exact reached_map x _ f.toRingHom

/-- From generation in the localization to cleared generation on
the entire cylinder. -/
theorem covers_of_generates {K : Type*} [Field K] {n j : ℕ} (hn : 0 < n)
    (F : Double K j →ₐ[K] Double K n) (hF : F (t K j) = t K n)
    (h : ((⟨F (xyz K j 2), F (xyz K j 0), F (xyz K j 1), F (X 0), F (X 1)⟩ :
        Frame (Double K n)).map (inc K n).toRingHom).Generates K
      (C (param K n)) (C (invParam K n))) :
    Covers (t K n) F.toRingHom := by
  let g := (inc K n).comp F
  let U := cleared K (t K j) g
  have hmem (a) : g a ∈ U := reached_map _ _ _
  have ht : g (t K j) = C (param K n) := by rw [show g = _ from rfl, AlgHom.comp_apply, hF, inc_t]
  have ht' : C (param K n) ∈ U := ht ▸ hmem _
  have hs : C (invParam K n) ∈ U := by
    refine ⟨1, 1, ?_⟩
    change g 1 = g (t K j) ^ 1 * _
    rw [ht, pow_one, param_unit_C, map_one]
  intro b
  obtain ⟨l,a,ha⟩ := h U ht' hs ⟨hmem _, hmem _, hmem _, hmem _, hmem _⟩ (inc K n b)
  refine ⟨l, a, inc_injective K n hn ?_⟩
  change inc K n (F a) = inc K n (t K n ^ l * b)
  change inc K n (F a) = inc K n (F (t K j)) ^ l * inc K n b at ha
  rwa [map_mul, map_pow, ← hF]

end KorasRussell.Stable
