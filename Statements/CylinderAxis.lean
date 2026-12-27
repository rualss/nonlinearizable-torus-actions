module

public import KorasRussell.Cylinders.Linear.AxisObstruction

public import KorasRussell.Cylinders.UnitSlope

/-! # The axis and the degree-one obstruction -/

public section
namespace KorasRussell.Results

/-- The restriction to the x-axis is a scalar change of coordinate. -/
theorem baseEquiv_x :
  ∀ (k : Type*) [Field k] [CharZero k] (p q d e : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d → 2 ≤ e →
    ∀ φ : KR k p q d ≃ₐ[k] KR k p q e,
      ∃ c : k, c ≠ 0 ∧ φ (KR.x k p q d) = algebraMap k _ c * KR.x k p q e :=
  @KorasRussell.baseEquiv_x

/-- All additive flows on the original threefold fix x. -/
theorem kr_lnd_x :
  ∀ (k : Type*) [Field k] [CharZero k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ D : Derivation k (KR k p q d) (KR k p q d), LND.LocallyNilpotent D → D (KR.x k p q d) = 0 :=
  @KorasRussell.kr_lnd_x

/-- The threefold is not polynomial, with an arbitrary set of potential coordinates. -/
theorem kr_notPolynomial :
  ∀ (k : Type*) [Field k] [CharZero k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d → ∀ ι : Type*,
    ¬ Nonempty (KR k p q d ≃ₐ[k] MvPolynomial ι k) :=
  @KorasRussell.kr_notPolynomial

/-- The unit-slope case of the coordinate obstruction. -/
theorem unitSlopeNotCoordinate :
  ∀ (k : Type*) [Field k] [CharZero k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ f g : KR k p q d, IsUnit g →
    ¬ ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k,
      φ (Polynomial.C f + Polynomial.X * Polynomial.C g) = MvPolynomial.X 0 :=
  @KorasRussell.unitSlopeNotCoordinate

universe u

/-- The bracket obstruction applies to every locally nilpotent derivation moving x. -/
theorem movingXRank :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (p q d : ℕ), 2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ E : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)),
    LND.LocallyNilpotent (k := k) (B := Polynomial (KR k p q d)) E →
    E (Polynomial.C (KR.x k p q d)) ≠ 0 →
    let D : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)) :=
      (Polynomial.derivative' (R := KR k p q d)).restrictScalars k
    3 ≤ LND.bracketRank (k := k) (B := Polynomial (KR k p q d)) D E ∧
    ¬ ∃ a : Fin 2 → LND.common (k := k) (B := Polynomial (KR k p q d)) D E,
      AlgebraicIndependent k a :=
  @KorasRussell.movingXRank

/-- The marked function cannot be linear in a freely adjoined variable. -/
theorem cylinderXNotLinear :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T,
      (φ (Polynomial.C (KR.x k p q d))).natDegree ≠ 1 :=
  @KorasRussell.cylinderXNotLinear

/-- The corresponding obstruction for a derivation with a global slice. -/
theorem sliceXNotLinear :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ E : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)),
    LND.LocallyNilpotent (k := k) (B := Polynomial (KR k p q d)) E →
    ∀ w : Polynomial (KR k p q d), E w = 1 →
    E (E (Polynomial.C (KR.x k p q d))) = 0 → E (Polynomial.C (KR.x k p q d)) = 0 :=
  @KorasRussell.sliceXNotLinear

/-- The parameter subalgebra is algebraically closed inside S when all
scalar fibres are nonempty and all but finitely many are integral. -/
theorem polynomialDescent :
  ∀ {k S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] {b g : S},
    Transcendental k b →
    (∀ α : k, ¬ IsUnit (b - algebraMap k S α)) →
    (∃ U : Set k, U.Finite ∧ ∀ α : k, α ∉ U → Prime (b - algebraMap k S α)) →
    IsAlgebraic (Algebra.adjoin k {b}) g → ∃ P : Polynomial k, Polynomial.aeval b P = g :=
  @KorasRussell.Cylinders.Linear.polynomial_descent

end KorasRussell.Results
