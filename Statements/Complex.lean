module

public import KorasRussell.Complex

/-! # Specializations at the field of complex numbers -/

public section
namespace KorasRussell.Results

open MvPolynomial Deformations

theorem complexCylinders :
    ∀ (p q d e : ℕ) (Q P : MvPolynomial (Fin 3) ℂ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d → 2 ≤ e → aeval (![0,0,0] : Fin 3 → ℂ) Q ≠ 0 →
    ((∃ φ : Polynomial (Base p q e P) ≃ₐ[ℂ] Polynomial (Base p q d Q),
        φ (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q)) ↔
      ∃ c : ℂ, c ≠ 0 ∧
        aeval ![0,C c^q*X 0,C c^p*X 1] P - C c^(p*q)*aeval ![0,X 0,X 1] Q
          ∈ (Ideal.span {X 0^(p-1), X 1^(q-1)} : Ideal (MvPolynomial (Fin 2) ℂ))) :=
  ComplexResults.relativeCylinders

theorem complexSeparated :
    ∀ p q d : ℕ, 2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (T : Type) [CommRing T] [Algebra ℂ T]
      (e : Polynomial (KR ℂ p q d) ≃ₐ[ℂ] Polynomial T) (a b : T), a ≠ 0 →
    ∀ P : Polynomial ℂ, 0 < P.natDegree →
      e (Polynomial.C (KR.x ℂ p q d)) ≠
        Polynomial.C a * P.map (algebraMap ℂ T) + Polynomial.C b :=
  ComplexResults.firstFunction

theorem complexFactorial :
    ∀ (p q d s : ℕ) (Q : Polynomial ℂ), 0 < p → Nat.Coprime p q → 0 < d → Q ≠ 0 →
    let R := PolynomialCover.Stabilized p q d Q s
    IsDomain R ∧ UniqueFactorizationMonoid R ∧
    (∀ v : R, IsUnit v ↔ ∃ z : ℂ, z ≠ 0 ∧ algebraMap ℂ R z = v) ∧
    ∀ t : ℂ, IsDomain (R ⧸ Ideal.span {PolynomialCover.u p q d Q s - algebraMap ℂ R t}) :=
  ComplexResults.complexCover

end KorasRussell.Results
