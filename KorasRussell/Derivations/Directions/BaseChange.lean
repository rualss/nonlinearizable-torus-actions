module

public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Tactic.FinCases
public import KorasRussell.Derivations.Directions.Definitions

/-!
# Specializing the direction equations

Membership of every coefficient in a test ideal is equivalent to the vanishing
of the specialized polynomials over its quotient. The quotient may contain
nilpotents, so this retains scheme-theoretic information.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem direction_X (a : Fin 4 → R) (i : Fin 4) :
    direction a (X i) = C (a i) := mkDerivation_X _ _ _

@[simp] theorem change_X (f : R →+* S) (D : VectorField R) (i : Fin 4) :
    change f D (X i) = MvPolynomial.map f (D (X i)) := mkDerivation_X _ _ _

@[simp] theorem change_direction (f : R →+* S) (a : Fin 4 → R) :
    change f (direction a) = direction (f ∘ a) := by
  apply derivation_ext
  intro i
  rw [change_X, direction_X, direction_X, map_C]
  rfl

theorem change_apply (f : R →+* S) (D : VectorField R) (p : Space R) :
    MvPolynomial.map f (D p) = change f D (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [derivation_C, map_zero, map_C, derivation_C]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, map_X,
      hp, Derivation.leibniz, change_X, smul_eq_mul, smul_eq_mul]

theorem change_comp (f : R →+* S) (h : S →+* T) (D : VectorField R) :
    change h (change f D) = change (h.comp f) D := by
  apply derivation_ext
  intro i
  rw [change_X, change_X, change_X, map_map]

theorem change_lie (f : R →+* S) (D E : VectorField R) :
    change f ⁅D,E⁆ = ⁅change f D, change f E⁆ := by
  apply derivation_ext
  intro i
  rw [change_X, Derivation.commutator_apply, Derivation.commutator_apply, map_sub,
    change_apply f D (E (X i)), change_apply f E (D (X i)), change_X, change_X]

theorem map_minor (f : R →+* S) (D E : VectorField R) (i j l : Fin 4) :
    MvPolynomial.map f (minor D E i j l) = minor (change f D) (change f E) i j l := by
  simp [minor, Matrix.det_fin_three, ← change_lie]

theorem map_zero_iff (I : Ideal R) (p : Space R) :
    MvPolynomial.map (Ideal.Quotient.mk I) p = 0 ↔ ∀ m, p.coeff m ∈ I := by
  constructor
  · intro h m
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← MvPolynomial.coeff_map, h]
    rfl
  · intro h
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem.mpr (h m)]
    rfl

/-- All order-three minors vanish identically over the coefficient ring. -/
def Satisfies (D : VectorField R) (a : Fin 4 → R) : Prop :=
  ∀ i j l, minor D (direction a) i j l = 0

/-- Coefficient ideal criterion for any test ideal. -/
theorem equations_le_iff (D : VectorField R) (I : Ideal (Space R)) :
    equations D ≤ I ↔ Satisfies (change ((Ideal.Quotient.mk I).comp C) D)
      ((Ideal.Quotient.mk I) ∘ X) := by
  have he (i j l : Fin 4) :
      minor (change ((Ideal.Quotient.mk I).comp C) D)
        (direction ((Ideal.Quotient.mk I) ∘ X)) i j l = 0 ↔
      ∀ m, (minor (change (C : R →+* Space R) D) (direction X) i j l).coeff m ∈ I := by
    rw [← map_zero_iff, map_minor, change_comp, change_direction]
  rw [equations, Ideal.span_le]
  constructor
  · intro h i j l
    exact (he i j l).mpr fun m => h ⟨i, j, l, m, rfl⟩
  · intro h p hp
    obtain ⟨i, j, l, m, rfl⟩ := hp
    exact (he i j l).mp (h i j l) m

@[simp] theorem change_family (f : R →+* S) (τ : R) :
    change f (family τ) = family (f τ) := by
  apply derivation_ext
  intro i
  rw [change_X]
  fin_cases i <;> simp [family, map_ofNat]

@[simp] theorem change_fixed (f : R →+* S) :
    change f (fixedFourth R) = fixedFourth S := by
  apply derivation_ext
  intro i
  rw [change_X]
  fin_cases i <;> simp [fixedFourth, map_ofNat]

end KorasRussell.LND.Directions
