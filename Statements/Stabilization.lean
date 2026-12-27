module

public import KorasRussell.Stabilization.Family

/-!
# Statements for the two-variable stabilization

The congruences are in the whole polynomial ring in the two free
variables. The threshold is asserted uniformly in the modification
exponent, with no assertion selecting one of the two possible values.
-/

public section
namespace KorasRussell.Results

open MvPolynomial Stable

theorem markedDouble :
    ∀ (k : Type*) [Field k] [CharZero k] (q : ℕ), Odd q →
      ∃ φ : MvPolynomial (Fin 2) (KR k 2 1 2) ≃ₐ[k] MvPolynomial (Fin 2) (KR k 2 q 2),
        φ (C (KR.t k 2 1 2)) = C (KR.t k 2 q 2) ∧
        C (KR.t k 2 q 2) ∣ φ (C (KR.x k 2 1 2)) - C (KR.x k 2 q 2) ∧
        C (KR.t k 2 q 2) ∣ φ (C (KR.y k 2 1 2)) - C (KR.y k 2 q 2) ∧
        C (KR.t k 2 q 2) ∣ φ (C (KR.z k 2 1 2)) - C (KR.z k 2 q 2) :=
  @oddDoubleCylinder

theorem doubleOverLine :
    ∀ (k : Type*) [Field k] [CharZero k] (q : ℕ), Odd q →
    letI := lineAlgebra k (t k 1)
    letI := lineAlgebra k (t k q)
    ∃ φ : Double k 1 ≃ₐ[Polynomial k] Double k q,
      φ (t k 1) = t k q ∧ ∀ i, t k q ∣ φ (xyz k 1 i) - xyz k q i :=
  @oddDoubleOverLine

theorem punctured :
    ∀ (k : Type*) [Field k] [CharZero k] (j n : ℕ), Odd j → Odd n →
    ∃ (f : Double k j →ₐ[k] Double k n)
      (g : Localization.Away (t k j) ≃ₐ[k] Localization.Away (t k n)),
      Marked f ∧ ∀ a : Double k j,
        g (algebraMap (Double k j) _ a) = algebraMap (Double k n) _ (f a) :=
  @puncturedComparison

theorem localizes :
    ∀ (k : Type*) [Field k] [CharZero k] (j n : ℕ), Odd j → Odd n →
    ∀ f : Double k j →ₐ[k] Double k n, f (t k j) = t k n →
    Gluing.Covers (t k n) f.toRingHom →
    ∃ g : Localization.Away (t k j) ≃ₐ[k] Localization.Away (t k n),
      ∀ a : Double k j, g (algebraMap (Double k j) _ a) = algebraMap (Double k n) _ (f a) :=
  @localizedTransition

theorem family :
    ∀ (k : Type*) [Field k] [CharZero k] (q d : ℕ), Odd q → 2 ≤ d →
    Nonempty (MvPolynomial (Fin 2) (KR k 2 q d) ≃ₐ[k] MvPolynomial (Fin 5) k) :=
  @oddPolynomial

theorem cubic :
    Nonempty (MvPolynomial (Fin 2) (KR ℂ 2 3 2) ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  russellCubic

theorem higher :
    ∀ (k : Type*) [Field k] [CharZero k] (q d m : ℕ), Odd q → 2 ≤ d → 2 ≤ m →
    Nonempty (MvPolynomial (Fin m) (KR k 2 q d) ≃ₐ[k] MvPolynomial (Fin (m+3)) k) :=
  @oddPolynomialHigher

theorem threshold :
    ∀ (k : Type*) [Field k] [CharZero k] (q : ℕ), Odd q → 3 ≤ q →
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
      (Nonempty (MvPolynomial (Fin m) (KR k 2 q d) ≃ₐ[k] MvPolynomial (Fin (m+3)) k)
        ↔ r ≤ m) :=
  @stabilizationThreshold

end KorasRussell.Results
