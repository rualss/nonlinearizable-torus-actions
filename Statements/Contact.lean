module

public import KorasRussell.CyclicCovers.Contact

public import KorasRussell.CyclicCovers.Pullback
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Algebra.Polynomial.Derivative

/-! # Specifications for ordinary local contact obstructions -/

@[expose] public section

open Polynomial IsLocalRing
open KorasRussell.PolynomialCover

namespace KorasRussell.Results

/-- At every prime of the cylinder, the marked function cannot be the
sum of a critical polynomial value and a product of two nonunits. -/
theorem localContact :
  ∀ {K : Type*} [Field K] [IsAlgClosed K] (p q d k : ℕ),
    0 < p → Nat.Coprime p q → 0 < d →
    ∀ (P : Ideal (Base K p q d k)) [P.IsPrime] (Q : K[X]), 2 ≤ Q.natDegree →
    ∀ H F G : Localization.AtPrime P,
      aeval H (derivative Q) ∈ maximalIdeal (Localization.AtPrime P) →
      F ∈ maximalIdeal (Localization.AtPrime P) → G ∈ maximalIdeal (Localization.AtPrime P) →
      algebraMap _ (Localization.AtPrime P) (marked K p q d k) ≠ aeval H Q + F * G :=
  @KorasRussell.PolynomialCover.local_contact

/-- Contact, §3. The local power obstruction includes all primes of
the singular locus of the special fibre. -/
theorem localPowerContact :
  ∀ {K : Type*} [Field K] [IsAlgClosed K] (p q d k : ℕ),
    0 < p → Nat.Coprime p q → 0 < d →
    ∀ (P : Ideal (Base K p q d k)) [P.IsPrime] (m : ℕ), 2 ≤ m →
    ∀ H F G : Localization.AtPrime P,
      H ∈ maximalIdeal (Localization.AtPrime P) →
      F ∈ maximalIdeal (Localization.AtPrime P) → G ∈ maximalIdeal (Localization.AtPrime P) →
      algebraMap _ (Localization.AtPrime P) (marked K p q d k) ≠ H ^ m + F * G :=
  @KorasRussell.PolynomialCover.local_power_contact

end KorasRussell.Results
