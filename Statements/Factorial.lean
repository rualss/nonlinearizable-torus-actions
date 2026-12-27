module

public import KorasRussell.CyclicCovers.Intrinsic

public import KorasRussell.CyclicCovers.Pullback
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Specifications for polynomial base changes -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Results

/-- Contact, §2, Theorem 2. All fibres of the parameter are integral.
The number of auxiliary variables includes zero. -/
theorem cover :
  ∀ {K : Type*} [Field K] [IsAlgClosed K] (p q d : ℕ) (Q : K[X]) (k : ℕ),
    0 < p → Nat.Coprime p q → 0 < d → Q ≠ 0 →
    IsDomain (Stabilized p q d Q k) ∧
    UniqueFactorizationMonoid (Stabilized p q d Q k) ∧
    (∀ a : Stabilized p q d Q k, IsUnit a ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap K (Stabilized p q d Q k) c = a) ∧
    ∀ α : K, Prime (u p q d Q k - algebraMap K (Stabilized p q d Q k) α) :=
  @universal_factoriality

/-- Comparison with the intrinsic base change along the marked function. -/
theorem comparisonEquiv :
  ∀ {K : Type*} [CommRing K] (p q d k : ℕ) (Q : K[X]),
    ∃ e : Stabilized p q d Q k ≃ₐ[K] Pullback Q (marked K p q d k),
      e (u p q d Q k) = Pullback.parameter Q (marked K p q d k) ∧
      ∀ i : Fin k, e (MvPolynomial.X i) =
        Pullback.base Q (marked K p q d k) (MvPolynomial.X i) :=
  @baseChange

/-- The intrinsic polynomial base change, with its marked parameter. -/
theorem intrinsic :
  ∀ {K : Type*} [Field K] [IsAlgClosed K] (p q d k : ℕ) (Q : K[X]),
    0 < p → Nat.Coprime p q → 0 < d → Q ≠ 0 →
    IsDomain (Pullback Q (marked K p q d k)) ∧
    UniqueFactorizationMonoid (Pullback Q (marked K p q d k)) ∧
    (∀ a : Pullback Q (marked K p q d k), IsUnit a ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback Q (marked K p q d k)) c = a) ∧
    ∀ α : K, Prime (Pullback.parameter Q (marked K p q d k) -
      algebraMap K (Pullback Q (marked K p q d k)) α) :=
  @pullback_factoriality

end KorasRussell.Results
