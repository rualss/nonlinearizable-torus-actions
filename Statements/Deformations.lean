module

public import KorasRussell.Deformations.CubicPencil

/-!
# The classification over the axis

The independent variables of the perturbations are x,z,t.
The residue class on the right of the first comparison is in the
two-variable algebra of the cusp modulo its partial derivatives.
-/

public section
namespace KorasRussell.Results
open MvPolynomial Deformations

theorem deformedCylinder :
    ∀ {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
      (p q d e : ℕ) (Q P : Trio k), 2 ≤ p → 2 ≤ q → Nat.Coprime p q →
      2 ≤ d → 2 ≤ e → originValue Q ≠ 0 →
      ((∃ f : Polynomial (Base p q e P) ≃ₐ[k] Polynomial (Base p q d Q),
        f (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q)) ↔
        ∃ c : k, c ≠ 0 ∧
          at3 P 0 (C c^q * X 0) (C c^p * X 1) - C c^(p*q) * at3 Q 0 (X 0) (X 1)
          ∈ (Ideal.span {X 0^(p-1), X 1^(q-1)} : Ideal (Plane k))) :=
  @Deformations.classification

theorem deformedStable :
    ∀ {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
      (p q d e : ℕ) (Q P : Trio k), 2 ≤ p → 2 ≤ q → Nat.Coprime p q →
      2 ≤ d → 2 ≤ e → originValue Q ≠ 0 → ∀ m : ℕ, 0 < m →
      ((∃ f : MvPolynomial (Fin m) (Base p q e P) ≃ₐ[k] MvPolynomial (Fin m) (Base p q d Q),
        f (C (x p q e P)) = C (x p q d Q)) ↔ ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c) :=
  @stable_classification

theorem deformedLine :
    ∀ {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
      (p q d e : ℕ) (Q P : Trio k), 2 ≤ p → 2 ≤ q → Nat.Coprime p q →
      2 ≤ d → 2 ≤ e → originValue Q ≠ 0 →
    letI := lineAlgebra k (Polynomial.C (x p q e P))
    letI := lineAlgebra k (Polynomial.C (x p q d Q))
    Nonempty (Polynomial (Base p q e P) ≃ₐ[Polynomial k] Polynomial (Base p q d Q)) ↔
      ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c :=
  @over_axis

theorem deformedNecessary :
    ∀ {k : Type*} [Field k] {p q d e m : ℕ} {P Q : Trio k} [IsAlgClosed k],
      2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d → 2 ≤ e →
    ∀ f : Stabilized p q e P m ≃ₐ[k] Stabilized p q d Q m,
      f (C (x p q e P)) = C (x p q d Q) → ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c :=
  @necessary

theorem deformedSufficient :
    ∀ {k : Type*} [Field k] {p q d e : ℕ} {P Q : Trio k} [CharZero k],
      0 < p → 0 < q → 2 ≤ d → 2 ≤ e → originValue Q ≠ 0 →
    ∀ {c : k}, c ≠ 0 → matchAt p q Q P c →
    ∃ f : Polynomial (Base p q e P) ≃ₐ[k] Polynomial (Base p q d Q),
      f (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q) :=
  @sufficient

theorem cubicPencil :
    ∀ {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] (a b : k) (d e m : ℕ),
      2 ≤ d → 2 ≤ e → 0 < m →
      ((∃ f : Stabilized 2 3 e (pencil b) m ≃ₐ[k] Stabilized 2 3 d (pencil a) m,
        f (C (x 2 3 e (pencil b))) = C (x 2 3 d (pencil a))) ↔ a^3 = b^3) :=
  @pencil_classification

end KorasRussell.Results
