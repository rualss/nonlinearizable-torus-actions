module

public import KorasRussell.Deformations.CubicPencil
public import KorasRussell.Cylinders.Separated.Independent
public import KorasRussell.CyclicCovers.Intrinsic
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Consequences over the complex numbers

These specializations also check that the required algebraic closure
instance is available from the library root. The last assertion uses
the actual quotient by each parameter level.
-/

public section
noncomputable section

namespace KorasRussell.ComplexResults

open MvPolynomial Deformations

theorem relativeCylinders (p q d e : ℕ) (Q P : MvPolynomial (Fin 3) ℂ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e)
    (hQ : aeval (![0,0,0] : Fin 3 → ℂ) Q ≠ 0) :
    (∃ f : Polynomial (Base p q e P) ≃ₐ[ℂ] Polynomial (Base p q d Q),
        f (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q)) ↔
      ∃ c : ℂ, c ≠ 0 ∧
        aeval ![0,C c^q*X 0,C c^p*X 1] P - C c^(p*q)*aeval ![0,X 0,X 1] Q
          ∈ (Ideal.span {X 0^(p-1), X 1^(q-1)} : Ideal (MvPolynomial (Fin 2) ℂ)) :=
  Deformations.classification p q d e Q P hp hq hc hd he hQ

theorem firstFunction (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (T : Type) [CommRing T] [Algebra ℂ T]
    (φ : Polynomial (KR ℂ p q d) ≃ₐ[ℂ] Polynomial T) (a b : T) (ha : a ≠ 0)
    (P : Polynomial ℂ) (hP : 0 < P.natDegree) :
    φ (Polynomial.C (KR.x ℂ p q d)) ≠
      Polynomial.C a * P.map (algebraMap ℂ T) + Polynomial.C b :=
  cylinderXNotSeparated ℂ T p q d hp hq hc hd φ a b ha P hP

open PolynomialCover in
theorem complexCover (p q d m : ℕ) (Q : Polynomial ℂ)
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) (hQ : Q ≠ 0) :
    let B := PolynomialCover.Stabilized p q d Q m
    IsDomain B ∧ UniqueFactorizationMonoid B ∧
    (∀ v : B, IsUnit v ↔ ∃ c : ℂ, c ≠ 0 ∧ algebraMap ℂ B c = v) ∧
    ∀ a : ℂ, IsDomain (B ⧸ Ideal.span {u p q d Q m - algebraMap ℂ B a}) := by
  obtain ⟨hb,hf,hu,ha⟩ := universal_factoriality p q d Q m hp hc hd hQ
  exact ⟨hb,hf,hu,fun a => (Ideal.Quotient.isDomain_iff_prime _).mpr
    ((Ideal.span_singleton_prime (ha a).ne_zero).mpr (ha a))⟩

end KorasRussell.ComplexResults
