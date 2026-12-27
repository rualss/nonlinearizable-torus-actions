module

public import KorasRussell.Cylinders.Equivalence
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Stabilizations and the marked line

The one-cylinder comparison fixes the structural map from the polynomial
algebra of the line. It identifies *all* positive stabilization levels.
The level zero comparison is a separate problem.
-/

@[expose] public section
noncomputable section

namespace KorasRussell

open MvPolynomial

/-- Adjoining exactly `m` independent coordinates. -/
abbrev Cylinder (R : Type*) [CommRing R] (m : ℕ) := MvPolynomial (Fin m) R

section

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

/-- The structure map from the line determined by a marked element. -/
abbrev lineAlgebra (k : Type*) [CommRing k] [Algebra k A] (x : A) : Algebra (Polynomial k) A :=
  (Polynomial.aeval (R := k) x).toRingHom.toAlgebra

/-- View an algebra equivalence carrying `x` to `y` as an equivalence
over the polynomial algebra of the line. -/
def overLine (x : A) (y : B) (e : A ≃ₐ[k] B) (h : e x = y) :
    letI := lineAlgebra k x
    letI := lineAlgebra k y
    A ≃ₐ[Polynomial k] B := by
  letI := lineAlgebra k x
  letI := lineAlgebra k y
  refine AlgEquiv.ofCommutes e.toRingEquiv (fun P => ?_)
  change e (Polynomial.aeval x P) = Polynomial.aeval y P
  rw [← Polynomial.aeval_algHom_apply, h]

/-- Split off one variable at the coefficient end. -/
def splitCylinder (k A : Type*) [CommRing k] [CommRing A] [Algebra k A] (n : ℕ) :
    Cylinder A (n+1) ≃ₐ[k] Cylinder (Polynomial A) n :=
  ((renameEquiv A (finSuccEquiv n)).trans (optionEquivRight A (Fin n))).restrictScalars k

@[simp] theorem splitCylinder_C (k : Type*) [CommRing k] [Algebra k A] (n : ℕ) (a : A) :
    splitCylinder k A n (C a) = C (Polynomial.C a) := by
  simp [splitCylinder]

/-- Extend an equivalence over two marked axes by a common set of variables. -/
theorem extend_marked {x : A} {y : B} (n : ℕ)
    (e : Polynomial A ≃ₐ[k] Polynomial B) (h : e (Polynomial.C x) = Polynomial.C y) :
    ∃ φ : Cylinder A (n+1) ≃ₐ[k] Cylinder B (n+1), φ (C x) = C y := by
  refine ⟨((splitCylinder k A n).trans (mapAlgEquiv (Fin n) e)).trans
    (splitCylinder k B n).symm, ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply, splitCylinder_C,
    splitCylinder_C, mapAlgEquiv_apply, map_C]
  exact congrArg C h

/-- Flatten two sets of variables, in the chosen order. -/
def flatten (k : Type*) [CommRing k] (m n : ℕ) :
    Cylinder (Cylinder k n) m ≃ₐ[k] Cylinder k (m+n) :=
  (sumAlgEquiv k (Fin m) (Fin n)).symm.trans (renameEquiv k finSumFinEquiv)

/-- A polynomial presentation of the expected relative dimension. -/
def PolynomialAt (k : Type*) [CommRing k] (A : Type*) [CommRing A] [Algebra k A] (m : ℕ) :
    Prop := Nonempty (Cylinder A m ≃ₐ[k] Cylinder k (m+3))

theorem polynomialAt_add {m : ℕ} (hm : PolynomialAt k A m) (n : ℕ) :
    PolynomialAt k A (n+m) := by
  obtain ⟨e⟩ := hm
  rw [PolynomialAt, Nat.add_assoc]
  exact ⟨(((flatten A n m).symm.restrictScalars k).trans (mapAlgEquiv (Fin n) e)).trans (flatten k n (m+3))⟩

end

variable (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
  (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e)

include hp hq hd he

/-- The actual equivalence over the `x`-line for every positive number
of new variables. -/
theorem positiveCylinder (m : ℕ) (hm : 0 < m) :
    ∃ φ : Cylinder (KR k p q d) m ≃ₐ[k] Cylinder (KR k p q e) m,
      φ (C (KR.x k p q d)) = C (KR.x k p q e) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact extend_marked n (cylinderEquiv k p q d e hp hq hd he)
    (cylinderEquiv_x k p q d e hp hq hd he)

/-- The comparison as an equivalence of polynomial-line algebras. -/
theorem cylinderOverLine :
    letI := lineAlgebra k (Polynomial.C (KR.x k p q d))
    letI := lineAlgebra k (Polynomial.C (KR.x k p q e))
    Nonempty (Polynomial (KR k p q d) ≃ₐ[Polynomial k] Polynomial (KR k p q e)) := by
  obtain ⟨φ, hφ⟩ := cylinderEquivExists k p q d e hp hq hd he
  have e' := overLine (k := k) (Polynomial.C (KR.x k p q d))
    (Polynomial.C (KR.x k p q e)) φ hφ
  exact ⟨e'⟩

/-- Polynomiality at each positive level is independent of the modification exponent. -/
theorem polynomialAt_iff (m : ℕ) (hm : 0 < m) :
    PolynomialAt k (KR k p q d) m ↔ PolynomialAt k (KR k p q e) m := by
  obtain ⟨φ, _⟩ := positiveCylinder k p q d e hp hq hd he m hm
  exact ⟨fun ⟨ψ⟩ => ⟨φ.symm.trans ψ⟩, fun ⟨ψ⟩ => ⟨φ.trans ψ⟩⟩

/-- Equality of the sets of *positive* polynomial stabilization levels.
This includes the possibility that both sets are empty. -/
theorem positiveLevels :
    {m : ℕ | 0 < m ∧ PolynomialAt k (KR k p q d) m} =
    {m : ℕ | 0 < m ∧ PolynomialAt k (KR k p q e) m} := by
  ext m
  exact ⟨fun ⟨hm, h⟩ => ⟨hm, (polynomialAt_iff k p q d e hp hq hd he m hm).mp h⟩,
    fun ⟨hm, h⟩ => ⟨hm, (polynomialAt_iff k p q d e hp hq hd he m hm).mpr h⟩⟩

end KorasRussell
