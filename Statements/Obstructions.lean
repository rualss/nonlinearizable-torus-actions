module

public import KorasRussell.Cylinders.Separated.Independent
public import KorasRussell.Cylinders.Separated.LowDegree
public import KorasRussell.Cylinders.Coordinates.BaseObstruction
public import KorasRussell.Cylinders.Slopes.Affine

/-! # The first function and the original cylinder variable -/

public section
namespace KorasRussell.Results
universe u

/-- A nonconstant scalar polynomial of the free variable cannot give x
up to a nonzero slope and a translation from the coefficient ring. -/
theorem cylinderXNotSeparated :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) (a b : T), a ≠ 0 →
    ∀ P : Polynomial k, 0 < P.natDegree →
      φ (Polynomial.C (KR.x k p q d)) ≠
        Polynomial.C a * P.map (algebraMap k T) + Polynomial.C b :=
  @KorasRussell.cylinderXNotSeparated

/-- Shifting the argument by an element of the coefficient algebra is allowed. -/
theorem cylinderXNotTranslated :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) (a b r : T), a ≠ 0 →
    ∀ P : Polynomial k, 0 < P.natDegree →
      φ (Polynomial.C (KR.x k p q d)) ≠
        Polynomial.C a * (P.map (algebraMap k T)).comp (Polynomial.X - Polynomial.C r) + Polynomial.C b :=
  @KorasRussell.cylinderXNotTranslated

/-- No positive power occurs in a separated expression for x. -/
theorem cylinderXNotPower :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) (a b : T), a ≠ 0 →
    ∀ n : ℕ, 0 < n →
      φ (Polynomial.C (KR.x k p q d)) ≠
        Polynomial.C a * Polynomial.X ^ n + Polynomial.C b :=
  @KorasRussell.cylinderXNotPower

/-- The centre of the power may also be a function on the base. -/
theorem cylinderXNotShiftedPower :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) (a b r : T), a ≠ 0 →
    ∀ n : ℕ, 0 < n →
      φ (Polynomial.C (KR.x k p q d)) ≠
        Polynomial.C a * (Polynomial.X - Polynomial.C r) ^ n + Polynomial.C b :=
  @KorasRussell.cylinderXNotShiftedPower

/-- In low degree the polynomial argument may even have coefficients in T. -/
theorem cylinderXNotLowMonic :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) (a b : T), a ≠ 0 →
    ∀ P : Polynomial T, P.Monic → 0 < P.natDegree → P.natDegree ≤ min p q →
      φ (Polynomial.C (KR.x k p q d)) ≠ Polynomial.C a * P + Polynomial.C b :=
  @KorasRussell.cylinderXNotLowMonic

/-- A quadratic leading coefficient cannot divide the linear coefficient. -/
theorem cylinderXQuadratic :
  ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) (a b c : T), a ≠ 0 →
      φ (Polynomial.C (KR.x k p q d)) =
        Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C b →
      ¬ a ∣ c :=
  @KorasRussell.cylinderXQuadratic

/-- The separated obstruction stated using a derivation and a slice. -/
theorem sliceXNotSeparated :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ E : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)),
    LND.LocallyNilpotent (k := k) (B := Polynomial (KR k p q d)) E →
    ∀ w a b : Polynomial (KR k p q d), E w = 1 → E a = 0 → E b = 0 → a ≠ 0 →
    ∀ P : Polynomial k, 0 < P.natDegree →
      Polynomial.C (KR.x k p q d) ≠ a * Polynomial.aeval w P + b :=
  @KorasRussell.sliceXNotSeparated

/-- A nonzero additive field on the threefold has a polynomial plane
kernel, with the original x as a free generator. -/
theorem kernelAxis :
  ∀ (k : Type u) [Field k] [CharZero k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ D : Derivation k (KR k p q d) (KR k p q d), LND.LocallyNilpotent D → D ≠ 0 →
    ∃ e : Polynomial (Polynomial k) ≃ₐ[k] ↥(LND.constants D),
      (e (Polynomial.C Polynomial.X)).val = KR.x k p q d :=
  @KorasRussell.kernelAxis

/-- Leading coefficients in the original free variable of a coordinate. -/
theorem coordinateLeading :
  ∀ (k A : Type u) [Field k] [CharZero k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A],
    ∀ (φ : Polynomial A ≃ₐ[k] MvPolynomial (Fin 4) k) (F : Polynomial A),
      φ F = MvPolynomial.X 0 →
    ∃ δ : Derivation k A A, δ ≠ 0 ∧ LND.LocallyNilpotent δ ∧ δ F.leadingCoeff = 0 :=
  @KorasRussell.coordinateLeading

/-- The original coefficient ring contains no coordinate of the cylinder. -/
theorem baseNotCoordinate :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ f : KR k p q d, ¬ ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k,
      φ (Polynomial.C f) = MvPolynomial.X 0 :=
  @KorasRussell.baseNotCoordinate

/-- For an affine coordinate in the original cylinder variable the slope
vanishes on the line x=z=t=0. -/
theorem coordinateSlopeVanishes :
  ∀ (k : Type u) [Field k] [CharZero k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (b a : KR k p q d) (φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k),
      φ (Polynomial.C b + Polynomial.X * Polynomial.C a) = MvPolynomial.X 0 →
    ∀ ε : KR k p q d →ₐ[k] k, ε (KR.x k p q d) = 0 →
      ε (KR.z k p q d) = 0 → ε (KR.t k p q d) = 0 → ε a = 0 :=
  @KorasRussell.coordinateSlopeVanishes

/-- The nonzero slope is in the Derksen algebra. -/
theorem coordinateSlope :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (b a : KR k p q d) (φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k),
      φ (Polynomial.C b + Polynomial.X * Polynomial.C a) = MvPolynomial.X 0 →
    a ≠ 0 ∧ a ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} :=
  @KorasRussell.coordinateSlope

/-- When x divides the slope the residue of the constant term depends on y. -/
theorem coordinateResiduePole :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (b a : KR k p q d) (φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k),
      φ (Polynomial.C b + Polynomial.X * Polynomial.C a) = MvPolynomial.X 0 →
      KR.x k p q d ∣ a →
    ∀ t : KR k p q d, t ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} →
      ¬ KR.x k p q d ∣ b-t :=
  @KorasRussell.coordinateResiduePole

/-- No translation by an element of the coefficient ring puts the
constant term in the Derksen algebra. -/
theorem coordinateConstantPole :
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (p q d : ℕ),
    2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ (b a : KR k p q d) (φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k),
      φ (Polynomial.C b + Polynomial.X * Polynomial.C a) = MvPolynomial.X 0 →
    ∀ h : KR k p q d,
      b+a*h ∉ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} :=
  @KorasRussell.coordinateConstantPole

theorem cylinderXCoefficients :
    ∀ (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k] [CommRing T] [Algebra k T]
      (p q d : ℕ), 2 ≤ p → 2 ≤ q → Nat.Coprime p q → 2 ≤ d →
    ∀ φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T,
      let g := φ (Polynomial.C (KR.x k p q d))
      0 < g.natDegree → ∃ j : ℕ, 0 < j ∧ j < g.natDegree ∧
        LinearIndependent k ![g.coeff j, g.coeff g.natDegree] :=
  @KorasRussell.cylinderXCoefficients

end KorasRussell.Results
