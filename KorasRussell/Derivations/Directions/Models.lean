module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import KorasRussell.Derivations.Directions.Definitions

/-!
# Polynomial kernels in the two examples

The substitutions are triangular shears taken in different orders.
The conjugated field differentiates the first variable alone.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R : Type*} [CommRing R]

/-- First change of coordinates, allowing a parameter on the last shear. -/
def forward (τ : R) : Space R →ₐ[R] Space R :=
  let x : Space R := X 0
  let y := X 1 + x^2 * X 2^2
  aeval ![x, y, X 2 + x^2 * X 3^2, X 3 + C τ * x^2 * y^2]

def backward (τ : R) : Space R →ₐ[R] Space R :=
  let x : Space R := X 0
  let w := X 3 - C τ * x^2 * X 1^2
  let z := X 2 - x^2 * w^2
  aeval ![x, X 1 - x^2 * z^2, z, w]

def shear (τ : R) : Space R ≃ₐ[R] Space R :=
  AlgEquiv.ofAlgHom (forward τ) (backward τ)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [forward, backward])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [forward, backward])

/-- Second change of coordinates. -/
def move (R : Type*) [CommRing R] : Space R →ₐ[R] Space R :=
  let x : Space R := X 0
  let y := X 1 + x^2 * X 2^2
  aeval ![x, y, X 2 + x^2 * y^2, X 3]

def undo (R : Type*) [CommRing R] : Space R →ₐ[R] Space R :=
  let x : Space R := X 0
  let z := X 2 - x^2 * X 1^2
  aeval ![x, X 1 - x^2 * z^2, z, X 3]

def motion (R : Type*) [CommRing R] : Space R ≃ₐ[R] Space R :=
  AlgEquiv.ofAlgHom (move R) (undo R)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [move, undo])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [move, undo])

theorem torsionFree [HasUniqueDiv R] {σ : Type*} : HasUniqueDiv (MvPolynomial σ R) where
  nsmul_right_injective n hn p q h := by
    apply MvPolynomial.ext
    intro m
    apply nsmul_right_injective hn
    simpa only [AddMonoidAlgebra.coeff_smul_apply] using congrArg (fun f : MvPolynomial σ R => f.coeff m) h

/-- Intertwining on the generators extends to arbitrary polynomials. -/
theorem derivative_conjugacy (D : VectorField R)
    (e : Space R ≃ₐ[R] Polynomial (MvPolynomial (Fin 3) R))
    (h : ∀ i, e (D (X i)) = Polynomial.derivative (e (X i))) :
    Function.Semiconj e D Polynomial.derivative := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [derivation_C, map_zero, show e (C a) = Polynomial.C (C a) from e.commutes a,
      Polynomial.derivative_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, hp,
      h i, Polynomial.derivative_mul, mul_comm (e (X i)), add_comm]

/-- A derivative in a polynomial presentation exhibits its entire kernel. -/
theorem conjugate_kernel [HasUniqueDiv R] (D : VectorField R)
    (e : Space R ≃ₐ[R] Polynomial (MvPolynomial (Fin 3) R))
    (h : ∀ i, e (D (X i)) = Polynomial.derivative (e (X i))) :
    LocallyNilpotent D ∧ Nonempty (MvPolynomial (Fin 3) R ≃ₐ[R] constants D) := by
  have he := derivative_conjugacy D e h
  constructor
  · intro p
    refine ⟨(e p).natDegree + 1, e.injective ?_⟩
    rw [he.iterate_right, Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]
  · have : HasUniqueDiv (MvPolynomial (Fin 3) R) := torsionFree
    let f := e.symm.toAlgHom.comp (Polynomial.CAlgHom (R := R) (A := MvPolynomial (Fin 3) R))
    have hf (a : MvPolynomial (Fin 3) R) : e (f a) = Polynomial.C a :=
      e.apply_symm_apply _
    have hc (a : MvPolynomial (Fin 3) R) : f a ∈ constants D := by
      apply mem_constants.mpr
      apply e.injective
      rw [he (f a), hf, Polynomial.derivative_C, map_zero]
    refine ⟨AlgEquiv.ofBijective (f.codRestrict _ hc) ⟨?_, ?_⟩⟩
    · intro a b hab
      have hh : f a = f b := congrArg Subtype.val hab
      exact Polynomial.C_injective ((hf a).symm.trans ((congrArg e hh).trans (hf b)))
    · intro a
      have hd : Polynomial.derivative (e a) = 0 := by
        rw [← he a, show D a = 0 from a.property, map_zero]
      refine ⟨(e a).coeff 0, Subtype.ext (e.injective ?_)⟩
      exact (hf _).trans (Polynomial.eq_C_of_derivative_eq_zero hd).symm

theorem split₁ : finSuccEquiv R 3 (X 1) = Polynomial.C (X 0) :=
  finSuccEquiv_X_succ (j := (0 : Fin 3))

theorem split₂ : finSuccEquiv R 3 (X 2) = Polynomial.C (X 1) :=
  finSuccEquiv_X_succ (j := (1 : Fin 3))

theorem split₃ : finSuccEquiv R 3 (X 3) = Polynomial.C (X 2) :=
  finSuccEquiv_X_succ (j := (2 : Fin 3))

theorem splitC (τ : R) : finSuccEquiv R 3 (C τ) = Polynomial.C (C τ) :=
  (finSuccEquiv R 3).commutes τ

theorem family_conjugacy (τ : R) (i : Fin 4) :
    let e := (shear τ).trans (finSuccEquiv R 3)
    e (family τ (X i)) = Polynomial.derivative (e (X i)) := by
  change finSuccEquiv R 3 (forward τ (family τ (X i))) =
    Polynomial.derivative (finSuccEquiv R 3 (forward τ (X i)))
  fin_cases i <;>
    simp [family, forward, mkDerivation_X, split₁, split₂, split₃, splitC,
      finSuccEquiv_X_zero, Polynomial.derivative_sq, map_ofNat, Polynomial.derivative_mul]
  ring

theorem fixed_conjugacy (R : Type*) [CommRing R] (i : Fin 4) :
    let e := (motion R).trans (finSuccEquiv R 3)
    e (fixedFourth R (X i)) = Polynomial.derivative (e (X i)) := by
  change finSuccEquiv R 3 (move R (fixedFourth R (X i))) =
    Polynomial.derivative (finSuccEquiv R 3 (move R (X i)))
  fin_cases i <;>
    simp [fixedFourth, move, mkDerivation_X, split₁, split₂, split₃,
      finSuccEquiv_X_zero, Polynomial.derivative_sq, map_ofNat, Polynomial.derivative_mul]
  ring

theorem familyPolynomial [HasUniqueDiv R] (τ : R) :
    LocallyNilpotent (family τ) ∧ family τ (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) R ≃ₐ[R] constants (family τ)) := by
  obtain ⟨hl, he⟩ := conjugate_kernel _ _ (family_conjugacy τ)
  exact ⟨hl, by rw [family, mkDerivation_X]; rfl, he⟩

theorem fixedPolynomial (R : Type*) [CommRing R] [HasUniqueDiv R] :
    LocallyNilpotent (fixedFourth R) ∧ fixedFourth R (X 0) = 1 ∧
      Nonempty (MvPolynomial (Fin 3) R ≃ₐ[R] constants (fixedFourth R)) := by
  obtain ⟨hl, he⟩ := conjugate_kernel _ _ (fixed_conjugacy R)
  exact ⟨hl, by rw [fixedFourth, mkDerivation_X]; rfl, he⟩

end KorasRussell.LND.Directions
