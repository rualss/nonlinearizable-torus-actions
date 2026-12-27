module

public import ComplexityTwo.Projective
public import KorasRussell.Gluing.Atlas.QuillenSuslin
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Finite-precision normalization of a Jacobian

A matrix over a polynomial ring may be singular on the divisor. A right
inverse after clearing a power of the parameter, accurate to just one
additional order, suffices to find a basis for its integral lattice.
We use the projectivity criterion from the earlier complexity-two library.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing

open ComplexityTwo.Projective Matrix
open scoped Pointwise

abbrev Mat (n : ℕ) (A : Type*) := Matrix (Fin n) (Fin n) A

variable {A : Type*} [CommRing A] {n : ℕ}

theorem scalar_cancel [IsDomain A] {a : A} (ha : a ≠ 0) {u v : Fin n → A}
    (h : a • u = a • v) : u = v :=
  funext fun i => mul_left_cancel₀ ha (congrFun h i)

/-- In a square matrix identity with a nonzero scalar right hand side
one can exchange the factors even when the scalar is a nonunit. -/
theorem scalar_comm [IsDomain A] (J U : Mat n A) {r : A} (hr : r ≠ 0)
    (h : J * U = r • 1) : U * J = r • 1 := by
  have hd : J.det ≠ 0 := by
    have hu := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hu
    intro hz
    rw [hz, zero_mul] at hu
    exact (pow_ne_zero _ hr) hu.symm
  have he : J * (U * J) = J * (r • (1 : Mat n A)) := by
    rw [← Matrix.mul_assoc, h, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  have he' := congrArg (J.adjugate * ·) he
  rw [← Matrix.mul_assoc J.adjugate J, ← Matrix.mul_assoc J.adjugate J, Matrix.adjugate_mul,
    Matrix.smul_mul, Matrix.smul_mul, one_mul, one_mul] at he'
  exact Matrix.ext fun i j => mul_left_cancel₀ hd (congrFun (congrFun he' i) j)

/-- An inverse correct to one extra order can be made exact up to a
scalar congruent to one. -/
theorem exact_scalar [IsDomain A] {x : A} (hx : x ≠ 0) (hn : ¬ IsUnit x) (m : ℕ)
    (J U D : Mat n A) (he : J * U = x^m • D)
    (hD : (Ideal.Quotient.mk (Ideal.span {x})).mapMatrix D = 1) :
    ∃ (K : Mat n A) (r : A), x ∣ r - 1 ∧
      J*K = (x^m*r) • 1 ∧ K*J = (x^m*r) • 1 := by
  have hd : x ∣ D.det - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem,
      map_sub, map_one, RingHom.map_det, hD, Matrix.det_one, sub_self]
  have hd' : D.det ≠ 0 := by
    rintro h
    rw [h, zero_sub, dvd_neg, ← isUnit_iff_dvd_one] at hd
    exact hn hd
  have hp : J * (U * D.adjugate) = (x^m * D.det) • (1 : Mat n A) := by
    rw [← Matrix.mul_assoc, he, Matrix.smul_mul, Matrix.mul_adjugate, mul_smul]
  exact ⟨_, _, hd, hp, scalar_comm _ _ (mul_ne_zero (pow_ne_zero _ hx) hd') hp⟩

/-- Preimage under `J` of the vectors divisible by the prescribed power. -/
def lattice (x : A) (m : ℕ) (J : Mat n A) : Submodule A (Fin n → A) :=
  LinearMap.range (x^m • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A))) |>.comap J.mulVecLin

theorem mem_lattice {x : A} {m : ℕ} {J : Mat n A} {v : Fin n → A} :
    v ∈ lattice x m J ↔ ∃ w, x^m • w = J *ᵥ v := Iff.rfl

theorem lattice_lower (x : A) (m : ℕ) (J : Mat n A) (v : Fin n → A) :
    x^m • v ∈ lattice x m J :=
  mem_lattice.mpr ⟨J *ᵥ v, (Matrix.mulVec_smul _ _ _).symm⟩

variable [IsDomain A] {x : A} {m : ℕ} {J : Mat n A}

/-- Divide the image of each lattice vector by the specified power. -/
theorem normalized (hx : x ≠ 0) (m : ℕ) (J : Mat n A) :
    ∃ F : lattice x m J →ₗ[A] (Fin n → A), ∀ v, x^m • F v = J *ᵥ v.val :=
  pullback (x^m • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A)))
    (J.mulVecLin.comp (lattice x m J).subtype)
    (fun _ _ h => scalar_cancel (pow_ne_zero _ hx) h) (fun v => v.property)

omit [IsDomain A] in
theorem reduce_smul_one {r : A} (hr : x ∣ r - 1) (v : Fin n → A) :
    reduce x n (r • v) = reduce x n v := by
  have h : Ideal.Quotient.mk (Ideal.span {x}) r = 1 := by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {x})), Ideal.Quotient.eq,
      Ideal.mem_span_singleton]
    exact hr
  funext i
  change Ideal.Quotient.mk _ (r * v i) = _
  rw [map_mul, h, one_mul]
  rfl

theorem normalized_surj (hx : x ≠ 0) (F : lattice x m J →ₗ[A] (Fin n → A))
    (hF : ∀ v, x^m • F v = J *ᵥ v.val)
    (K : Mat n A) {r : A} (hr : x ∣ r - 1) (hJK : J*K = (x^m*r) • 1) :
    Function.Surjective ((reduce x n).comp F) := by
  intro b
  obtain ⟨v, rfl⟩ := reduce_surj x n b
  have h : x^m • r • v = J *ᵥ (K *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hJK, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul]
  let w : lattice x m J := ⟨K *ᵥ v, mem_lattice.mpr ⟨_, h⟩⟩
  have hw : F w = r • v := scalar_cancel (pow_ne_zero _ hx) ((hF w).trans h.symm)
  exact ⟨w, by rw [LinearMap.comp_apply, hw, reduce_smul_one hr]⟩

theorem normalized_kernel (hx : x ≠ 0) (F : lattice x m J →ₗ[A] (Fin n → A))
    (hF : ∀ v, x^m • F v = J *ᵥ v.val)
    (K : Mat n A) {r : A} (hr : x ∣ r - 1) (hKJ : K*J = (x^m*r) • 1) :
    ((reduce x n).comp F).ker = Ideal.span {x} • ⊤ := by
  ext v
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := reduce_zero x n _ h
    have hk : K *ᵥ F v = r • v.val := by
      apply scalar_cancel (pow_ne_zero m hx)
      rw [← Matrix.mulVec_smul, hF, Matrix.mulVec_mulVec, hKJ, Matrix.smul_mulVec,
        Matrix.one_mulVec, mul_smul]
    have hv : reduce x n v.val = 0 := by
      rw [← reduce_smul_one hr, ← hk, hw, Matrix.mulVec_smul]
      funext i
      change Ideal.Quotient.mk _ (x * _) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
    obtain ⟨a, ha⟩ := reduce_zero x n _ hv
    have ham : a ∈ lattice x m J := by
      refine mem_lattice.mpr ⟨w, scalar_cancel hx ?_⟩
      rw [smul_comm, ← hw, hF, ha, Matrix.mulVec_smul]
    exact ⟨⟨a, ham⟩, Submodule.mem_top, Subtype.ext ha.symm⟩
  · rintro ⟨v, _, rfl⟩
    rw [map_smul]
    funext j
    change Ideal.Quotient.mk _ (x * _) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

theorem lattice_rank [IsNoetherianRing A] (hx : x ≠ 0) (m : ℕ) (J : Mat n A) :
    Module.finrank A (lattice x m J) = n := by
  let f := (x^m • (LinearMap.id : (Fin n → A) →ₗ[A] (Fin n → A))).codRestrict
    (lattice x m J) (lattice_lower x m J)
  have hf : Function.Injective f :=
    fun _ _ h => scalar_cancel (pow_ne_zero _ hx) (congrArg Subtype.val h)
  have h₁ := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ := LinearMap.finrank_le_finrank_of_injective (lattice x m J).subtype_injective
  rw [Module.finrank_pi, Fintype.card_fin] at h₁ h₂
  exact le_antisymm h₂ h₁

/-- Finite-order normalization over affine space. The columns of `P`
span all vectors after inversion of `x`, while the columns of the
normalized matrix `W` span all vectors after reduction modulo `x`. -/
theorem polynomial_lattice {k : Type*} [Field k] {s : ℕ}
    {x : MvPolynomial (Fin s) k} (hx : x ≠ 0) (hn : ¬ IsUnit x) (m : ℕ)
    (J U D : Mat n (MvPolynomial (Fin s) k)) (he : J * U = x^m • D)
    (hD : (Ideal.Quotient.mk (Ideal.span {x})).mapMatrix D = 1) :
    ∃ P W : Mat n (MvPolynomial (Fin s) k),
      J * P = x^m • W ∧
      (∀ y, ∃ z, P *ᵥ z = x^m • y) ∧
      ∀ y, ∃ z, reduce x n (W *ᵥ z) = reduce x n y := by
  let R := MvPolynomial (Fin s) k
  let M := lattice x m J
  obtain ⟨K, r, hr, hJK, hKJ⟩ := exact_scalar hx hn m J U D he hD
  obtain ⟨F, hF⟩ := normalized hx m J
  have hsurj := normalized_surj hx F hF K hr hJK
  have hker := normalized_kernel hx F hF K hr hKJ
  have : Module.Projective R M :=
    projective M _ hsurj hker hx hn m (lattice_lower x m J)
  have : Module.Free R M :=
    MathlibExt.Algebra.Module.QuillenSuslinWanted.quillen_suslin
  let e : (Fin n → R) ≃ₗ[R] M :=
    (Module.finBasisOfFinrankEq R M (lattice_rank hx m J)).equivFun.symm
  let P := LinearMap.toMatrix' (M.subtype.comp e.toLinearMap)
  let W := LinearMap.toMatrix' (F.comp e.toLinearMap)
  have hP (z : Fin n → R) : P *ᵥ z = (e z).val := by
    rw [← Matrix.mulVecLin_apply, show P.mulVecLin = _ from LinearMap.mulVecLin_toMatrix' _]
    rfl
  have hW (z : Fin n → R) : W *ᵥ z = F (e z) := by
    rw [← Matrix.mulVecLin_apply, show W.mulVecLin = _ from LinearMap.mulVecLin_toMatrix' _]
    rfl
  refine ⟨P, W, ?_, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, hP, Matrix.smul_mulVec, hW, hF]
  · intro y
    let v : M := ⟨x^m • y, lattice_lower x m J y⟩
    exact ⟨e.symm v, by rw [hP, e.apply_symm_apply]⟩
  · intro y
    obtain ⟨v, hv⟩ := hsurj (reduce x n y)
    exact ⟨e.symm v, by rw [hW, e.apply_symm_apply]; exact hv⟩

end KorasRussell.Gluing
