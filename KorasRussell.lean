module

public import KorasRussell.Actions.Main
public import KorasRussell.Complex
public import KorasRussell.CyclicCovers.Contact
public import KorasRussell.CyclicCovers.Curves.AlgebraicDegree
public import KorasRussell.CyclicCovers.Curves.QuadraticPart
public import KorasRussell.CyclicCovers.Curves.TensorUnits
public import KorasRussell.CyclicCovers.Intrinsic
public import KorasRussell.CyclicCovers.Jacobian
public import KorasRussell.CyclicCovers.OpenSet
public import KorasRussell.CyclicCovers.Projection.Cubic
public import KorasRussell.CyclicCovers.Splitting.Bound
public import KorasRussell.CyclicCovers.Splitting.Coprime
public import KorasRussell.CyclicCovers.Splitting.Cyclic
public import KorasRussell.CyclicCovers.Splitting.Geometry
public import KorasRussell.CyclicCovers.Splitting.UnitLattice
public import KorasRussell.CyclicCovers.Splitting.UnitRank
public import KorasRussell.CyclicCovers.Verticality
public import KorasRussell.Cylinders.Bases.MakarLimanov
public import KorasRussell.Cylinders.Bases.Nonpolynomial
public import KorasRussell.Cylinders.Cancellation
public import KorasRussell.Cylinders.Coordinates.BaseObstruction
public import KorasRussell.Cylinders.Equivalence
public import KorasRussell.Cylinders.Linear.AxisObstruction
public import KorasRussell.Cylinders.Separated.Independent
public import KorasRussell.Cylinders.Separated.LowDegree
public import KorasRussell.Cylinders.Separated.Translation
public import KorasRussell.Cylinders.Slopes.Affine
public import KorasRussell.Cylinders.UnitSlope
public import KorasRussell.Deformations.CubicPencil
public import KorasRussell.Derivations.CommonKernel
public import KorasRussell.Derivations.Directions.Interpretation
public import KorasRussell.Derivations.Directions.Quadrics
public import KorasRussell.Derivations.Flow
public import KorasRussell.Derivations.Generators
public import KorasRussell.Derivations.LocalSlice
public import KorasRussell.Derivations.Rank
public import KorasRussell.Discriminant.PellGenerator
public import KorasRussell.Discriminant.Pencil
public import KorasRussell.Discriminant.Splitting
public import KorasRussell.Gluing.Polynomial
public import KorasRussell.RelativeCancellation.Freudenburg
public import KorasRussell.RelativeCancellation.Homogeneous
public import KorasRussell.RelativeCancellation.Line
public import KorasRussell.RelativeCancellation.MonomialResidue
public import KorasRussell.RelativeCancellation.OpenCancellation
public import KorasRussell.Stabilization.Elimination
public import KorasRussell.Stabilization.Family

/-!
Selected results for statement comparison. The constructions and their
individual proofs are in the imported modules. The corresponding statements
are maintained separately in the Statements library.
-/

public section
namespace KorasRussell.Results

open PolynomialCover Polynomial LND

theorem cylinders (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e) :
    ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial (KR k p q e),
      φ (C (KR.x k p q d)) = C (KR.x k p q e) :=
  cylinderEquivExists k p q d e hp hq hd he

theorem levels (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e) :
    {m : ℕ | 0 < m ∧ PolynomialAt k (KR k p q d) m} =
    {m : ℕ | 0 < m ∧ PolynomialAt k (KR k p q e) m} :=
  positiveLevels k p q d e hp hq hd he

theorem elimination (k : Type*) [CommRing k] (p d : ℕ) :
    ∃ e : KR k p 1 d ≃ₐ[k] MvPolynomial (Fin 3) k, e (KR.t k p 1 d) = axisPolynomial k p d :=
  ⟨KR.exponentOne k p d, KR.exponentOne_t k p d⟩

theorem cover {K : Type*} [Field K] [IsAlgClosed K] (p q d : ℕ) (Q : K[X]) (k : ℕ)
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) (hQ : Q ≠ 0) :
    IsDomain (Stabilized p q d Q k) ∧ UniqueFactorizationMonoid (Stabilized p q d Q k) ∧
    (∀ a : Stabilized p q d Q k, IsUnit a ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap K (Stabilized p q d Q k) c = a) ∧
    ∀ α : K, Prime (u p q d Q k - algebraMap K (Stabilized p q d Q k) α) :=
  universal_factoriality p q d Q k hp hc hd hQ

theorem comparisonEquiv {K : Type*} [CommRing K] (p q d k : ℕ) (Q : K[X]) :
    ∃ e : Stabilized p q d Q k ≃ₐ[K] Pullback Q (marked K p q d k),
      e (u p q d Q k) = Pullback.parameter Q (marked K p q d k) ∧
      ∀ i : Fin k, e (MvPolynomial.X i) = Pullback.base Q (marked K p q d k) (MvPolynomial.X i) :=
  baseChange p q d k Q

theorem intrinsic {K : Type*} [Field K] [IsAlgClosed K] (p q d k : ℕ) (Q : K[X])
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) (hQ : Q ≠ 0) :
    IsDomain (Pullback Q (marked K p q d k)) ∧
    UniqueFactorizationMonoid (Pullback Q (marked K p q d k)) ∧
    (∀ a : Pullback Q (marked K p q d k), IsUnit a ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback Q (marked K p q d k)) c = a) ∧
    ∀ α : K, Prime (Pullback.parameter Q (marked K p q d k) -
      algebraMap K (Pullback Q (marked K p q d k)) α) :=
  pullback_factoriality p q d k Q hp hc hd hQ

section

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

theorem slice (D : Derivation k B B) (s : B) (hs : D s = 1) :
    LocallyNilpotent D ↔ Function.Bijective (aeval (R := ↥(constants D)) s) :=
  sliceCriterion D s hs

theorem localSliceEquiv (D : Derivation k B B) (s : B) (hn : LocallyNilpotent D)
    (h : IsLeftRegular (D s)) (hc : D (D s) = 0) :
    let f : constants D := ⟨D s, hc⟩
    ∃ e : Polynomial (Localization.Away f) ≃ₐ[k] Localization.Away (D s),
      e X = algebraMap B _ s ∧
      ∀ a : constants D, e (C (algebraMap (constants D) (Localization.Away f) a)) =
        algebraMap B _ (a : B) :=
  localSlice D s hn h hc

end

theorem closed {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    (D : Derivation k B B) (hn : LocallyNilpotent D) (x y : B) (h : x*y ≠ 0) :
    x*y ∈ constants D ↔ x ∈ constants D ∧ y ∈ constants D :=
  factorialClosure D hn x y h

theorem logarithmic {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]
    (D : Derivation k B B) (hn : LocallyNilpotent D) (x : B) (h : x ∣ D x) :
    D x = 0 :=
  noLogDerivative D hn x h

/- Compare the inferred theorem types of the implementation with the
explicit reference statements. This keeps changes of the actual
declarations visible to the comparator. -/
theorem derksenInvariant : type_of% @KorasRussell.derksenInvariant :=
  @KorasRussell.derksenInvariant

theorem baseNotIsomorphic : type_of% @KorasRussell.baseNotIsomorphic :=
  @KorasRussell.baseNotIsomorphic

theorem cylinderCancellationFailure : type_of% @KorasRussell.cylinderCancellationFailure :=
  @KorasRussell.cylinderCancellationFailure

theorem makarLimanov : type_of% @KorasRussell.makarLimanov :=
  @KorasRussell.makarLimanov

theorem notPolynomial : type_of% @KorasRussell.notPolynomial :=
  @KorasRussell.notPolynomial

theorem stabilizationLevels : type_of% @KorasRussell.stabilizationLevels :=
  @KorasRussell.stabilizationLevels

theorem localContact : type_of% @KorasRussell.PolynomialCover.local_contact :=
  @KorasRussell.PolynomialCover.local_contact

theorem localPowerContact : type_of% @KorasRussell.PolynomialCover.local_power_contact :=
  @KorasRussell.PolynomialCover.local_power_contact

theorem lowDegreeVerticality : type_of% @KorasRussell.PolynomialCover.low_degree_verticality :=
  @KorasRussell.PolynomialCover.low_degree_verticality

theorem tangentVerticality :
    ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 2 ≤ p → p < q → Nat.Coprime p q → 2 ≤ d →
    ∀ φ : Base K p q d k ≃ₐ[K] T[X], 0 < (φ (marked K p q d k)).natDegree →
      (φ (marked K p q d k)).natDegree ≤ min (2 * p) q →
      derivative (φ (MvPolynomial.C (KR.z K p q d))) ∈ locusIn φ →
      ((locusIn φ).comap C).map C = locusIn φ :=
  @KorasRussell.PolynomialCover.tangent_verticality

theorem primitiveDiscriminant : type_of% @KorasRussell.Discriminant.primitive_discriminant :=
  @KorasRussell.Discriminant.primitive_discriminant

theorem discriminantPencil : type_of% @KorasRussell.Discriminant.discriminant_pencil :=
  @KorasRussell.Discriminant.discriminant_pencil

section

universe u
variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [UniqueFactorizationMonoid B] [Algebra k B]

theorem commonRank : type_of% (@KorasRussell.LND.commonRank k B _ _ _ _ _ _) :=
  (@KorasRussell.LND.commonRank k B _ _ _ _ _ _)

theorem commonPair : type_of% (@KorasRussell.LND.commonPair k B _ _ _ _ _ _) :=
  (@KorasRussell.LND.commonPair k B _ _ _ _ _ _)

theorem matrixRank :
    ∀ (D E : Derivation k B B), LocallyNilpotent D → LocallyNilpotent E →
    D ≠ 0 → E ≠ 0 → constants D ≠ constants E → Algebra.trdeg k B = 4 →
    ∀ {ι : Type u} [Finite ι] (g : ι → B), Algebra.adjoin k (Set.range g) = ⊤ →
      Algebra.trdeg k (common D E) + (Matrix.of fun (i : Fin 5) (j : ι) =>
        algebraMap B (FractionRing B)
          (![D, E, ⁅D,E⁆, ⁅D,⁅D,E⁆⁆, ⁅E,⁅D,E⁆⁆] i (g j))).rank = 4 :=
  (@KorasRussell.LND.matrixRank k B _ _ _ _ _ _)

theorem commonPairMinors : type_of% (@KorasRussell.LND.commonPairMinors k B _ _ _ _ _ _) :=
  (@KorasRussell.LND.commonPairMinors k B _ _ _ _ _ _)

theorem commonKernels : type_of% (@KorasRussell.LND.commonKernels k B _ _ _ _ _ _) :=
  (@KorasRussell.LND.commonKernels k B _ _ _ _ _ _)

end

theorem directionQuadrics : type_of% @KorasRussell.LND.Directions.directionQuadrics :=
  @KorasRussell.LND.Directions.directionQuadrics

theorem directionTest : type_of% @KorasRussell.LND.Directions.directionTest :=
  @KorasRussell.LND.Directions.directionTest

open LND.Directions MvPolynomial in
theorem familyIdeal :
    ∀ {R : Type*} [CommRing R] (τ : R), IsUnit (2 : R) →
      equations (family τ) = Ideal.span
        {X 0 ^ 2, X 0 * X 1, X 0 * X 2, X 0 * X 3, MvPolynomial.C τ * X 1 ^ 2,
          MvPolynomial.C τ * X 1 * X 2, X 1 * X 3, X 2 ^ 2, X 2 * X 3, X 3 ^ 2} :=
  @KorasRussell.LND.Directions.familyIdeal

theorem fixedIdeal : type_of% @KorasRussell.LND.Directions.fixedIdeal :=
  @KorasRussell.LND.Directions.fixedIdeal

theorem familyPolynomial : type_of% @KorasRussell.LND.Directions.familyPolynomial :=
  @KorasRussell.LND.Directions.familyPolynomial

theorem fixedPolynomial : type_of% @KorasRussell.LND.Directions.fixedPolynomial :=
  @KorasRussell.LND.Directions.fixedPolynomial

open LND.Directions MvPolynomial in
theorem familyChart :
    ∀ {R : Type*} [CommRing R] (τ : R), IsUnit (2 : R) →
      equations (family τ) ⊔ Ideal.span {X 1 - 1} =
        Ideal.span {X 1 - 1, MvPolynomial.C τ, X 0, X 3, X 2 ^ 2} :=
  @KorasRussell.LND.Directions.familyChart

theorem fixedChart : type_of% @KorasRussell.LND.Directions.fixedChart :=
  @KorasRussell.LND.Directions.fixedChart

theorem familyOtherCharts : type_of% @KorasRussell.LND.Directions.familyOtherCharts :=
  @KorasRussell.LND.Directions.familyOtherCharts

theorem fixedOtherCharts : type_of% @KorasRussell.LND.Directions.fixedOtherCharts :=
  @KorasRussell.LND.Directions.fixedOtherCharts

theorem familyObstruction : type_of% @KorasRussell.LND.Directions.familyObstruction :=
  @KorasRussell.LND.Directions.familyObstruction

theorem directionsCriterion : type_of% @KorasRussell.LND.Directions.directionsCriterion :=
  @KorasRussell.LND.Directions.directionsCriterion

theorem noDirections : type_of% @KorasRussell.LND.Directions.noDirections :=
  @KorasRussell.LND.Directions.noDirections

theorem oneDirection : type_of% @KorasRussell.LND.Directions.oneDirection :=
  @KorasRussell.LND.Directions.oneDirection

theorem genericCurve : type_of% @KorasRussell.PolynomialCover.Splitting.generic_curve :=
  @KorasRussell.PolynomialCover.Splitting.generic_curve

open MvPolynomial Relative.Model in
theorem homogeneousCancellation {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] (m r n : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r)
    (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
    (a b : A) (ha : e (MvPolynomial.C (u k m)) = MvPolynomial.C a)
    (hb : e (MvPolynomial.C (v m Polynomial.X (X 0 ^ (r-1)))) = MvPolynomial.C b) :
    ∃ φ : Three k ≃ₐ[k] A, φ (u k m) = a ∧ φ (v m Polynomial.X (X 0 ^ (r-1))) = b :=
  Relative.homogeneousCancellation m r n hm hr e a b ha hb

theorem baseEquiv_x : type_of% @KorasRussell.baseEquiv_x :=
  @KorasRussell.baseEquiv_x

theorem kr_lnd_x : type_of% @KorasRussell.kr_lnd_x :=
  @KorasRussell.kr_lnd_x

theorem kr_notPolynomial : type_of% @KorasRussell.kr_notPolynomial :=
  @KorasRussell.kr_notPolynomial

theorem unitSlopeNotCoordinate : type_of% @KorasRussell.unitSlopeNotCoordinate :=
  @KorasRussell.unitSlopeNotCoordinate

theorem movingXRank : type_of% @KorasRussell.movingXRank.{u} :=
  @KorasRussell.movingXRank.{u}

theorem cylinderXNotLinear : type_of% @KorasRussell.cylinderXNotLinear.{u} :=
  @KorasRussell.cylinderXNotLinear.{u}

theorem sliceXNotLinear : type_of% @KorasRussell.sliceXNotLinear.{u} :=
  @KorasRussell.sliceXNotLinear.{u}

theorem polynomialDescent : type_of% @KorasRussell.Cylinders.Linear.polynomial_descent.{u} :=
  @KorasRussell.Cylinders.Linear.polynomial_descent.{u}

theorem coprimeNonsplitting : type_of% @KorasRussell.PolynomialCover.Splitting.coprime_nonsplitting :=
  @KorasRussell.PolynomialCover.Splitting.coprime_nonsplitting

theorem branchesAtInfinity : type_of% @KorasRussell.PolynomialCover.Splitting.branches_at_infinity :=
  @KorasRussell.PolynomialCover.Splitting.branches_at_infinity

theorem cyclicSplitting : type_of% @KorasRussell.PolynomialCover.Splitting.cyclic_splitting :=
  @KorasRussell.PolynomialCover.Splitting.cyclic_splitting

theorem unitLattice : type_of% @KorasRussell.PolynomialCover.Splitting.unit_lattice :=
  @KorasRussell.PolynomialCover.Splitting.unit_lattice

theorem unitRankBound : type_of% @KorasRussell.PolynomialCover.Splitting.unit_rank_bound :=
  @KorasRussell.PolynomialCover.Splitting.unit_rank_bound

theorem splittingBound : type_of% @KorasRussell.PolynomialCover.Splitting.splitting_bound :=
  @KorasRussell.PolynomialCover.Splitting.splitting_bound

theorem reducedVertical : type_of% @KorasRussell.PolynomialCover.Splitting.reduced_vertical :=
  @KorasRussell.PolynomialCover.Splitting.reduced_vertical

theorem doubleSplitting : type_of% @KorasRussell.Discriminant.double_splitting :=
  @KorasRussell.Discriminant.double_splitting

theorem quadraticSplitting : type_of% @KorasRussell.Discriminant.quadratic_splitting :=
  @KorasRussell.Discriminant.quadratic_splitting

theorem polynomialPair : type_of% @KorasRussell.Relative.Model.polynomialPair :=
  @KorasRussell.Relative.Model.polynomialPair

theorem pairChart : type_of% @KorasRussell.Relative.Model.pairChart :=
  @KorasRussell.Relative.Model.pairChart

open MvPolynomial Relative.Model in
theorem openCancellation {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    (m : ℕ) (F : Polynomial k) (G : Plane k) (hF : F ≠ 0)
    (n : ℕ) (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
    (a b : A) (ha : e (MvPolynomial.C (u k m)) = MvPolynomial.C a) (hb : e (MvPolynomial.C (v m F G)) = MvPolynomial.C b) :
    ∃ φ : Polynomial (OpenBase F) ≃ₐ[k] Localization.Away (Polynomial.aeval a F * b),
      φ (Polynomial.C (algebraMap (Plane k) _ (X 0))) = algebraMap A _ a ∧
      φ (Polynomial.C (algebraMap (Plane k) _ (X 1))) = algebraMap A _ b :=
  Relative.Model.openCancellation m F G hF n e a b ha hb

section
variable {R : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]

theorem closedLine : type_of% (@KorasRussell.Relative.closedLine R _ _ _ _) :=
  (@KorasRussell.Relative.closedLine R _ _ _ _)

end

section
variable {R A : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]
    [CommRing A] [Algebra R A]

theorem cancelLine : type_of% (@KorasRussell.Relative.cancelLine R A _ _ _ _ _ _) :=
  (@KorasRussell.Relative.cancelLine R A _ _ _ _ _ _)

end

theorem fibreJacobian : type_of% @KorasRussell.PolynomialCover.fibreJacobian_radical :=
  @KorasRussell.PolynomialCover.fibreJacobian_radical

open MvPolynomial Gluing in
theorem glue {R : Type*} [CommRing R] {n : ℕ} {k : Type*} [Field k]
    {s : ℕ} {x : Poly s k} {t : R} [Algebra k R]
    (hx : x ≠ 0) (hn : ¬IsUnit x)
    (ht : IsLeftRegular (MvPolynomial.C t : Poly n R))
    (f : Poly s k →ₐ[k] Poly n R) (hf : f x = MvPolynomial.C t)
    (h : ∀ a, MvPolynomial.C t ∣ f a - MvPolynomial.C (eval 0 (f a)))
    (hc : Closed (MvPolynomial.C x) (eval₂Hom f.toRingHom (X : Fin n → Poly n R)))
    (u : Fin n → Poly n R) (ho : Covers (MvPolynomial.C t) (eval₂Hom f.toRingHom u)) :
    ∃ e : Poly n (Poly s k) ≃ₐ[k] Poly n R, e (MvPolynomial.C x) = MvPolynomial.C t ∧
        ∀ a, MvPolynomial.C t ∣ e (MvPolynomial.C a) - f a :=
  Gluing.glue_polynomial hx hn ht f hf h hc u ho

open Matrix MvPolynomial ComplexityTwo.Projective Gluing in
theorem lattice {n : ℕ} {k : Type*} [Field k] {s : ℕ}
    {x : MvPolynomial (Fin s) k} (hx : x ≠ 0) (hn : ¬ IsUnit x) (m : ℕ)
    (J U D : Mat n (MvPolynomial (Fin s) k)) (he : J * U = x^m • D)
    (hD : (Ideal.Quotient.mk (Ideal.span {x})).mapMatrix D = 1) :
    ∃ P W : Mat n (MvPolynomial (Fin s) k),
      J * P = x^m • W ∧
      (∀ y, ∃ z, P *ᵥ z = x^m • y) ∧
      ∀ y, ∃ z, reduce x n (W *ᵥ z) = reduce x n y :=
  Gluing.polynomial_lattice hx hn m J U D he hD

theorem kr_trdeg : type_of% @KorasRussell.kr_trdeg :=
  @KorasRussell.kr_trdeg

theorem cylinder_trdeg : type_of% @KorasRussell.cylinder_trdeg :=
  @KorasRussell.cylinder_trdeg

theorem projectionContact : type_of% @KorasRussell.PolynomialCover.Projection.projection_contact :=
  @KorasRussell.PolynomialCover.Projection.projection_contact

theorem cubicProjection : type_of% @KorasRussell.PolynomialCover.Projection.cubic_projection :=
  @KorasRussell.PolynomialCover.Projection.cubic_projection

open MvPolynomial Relative.Model in
theorem monomialResidue {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A] (m r n : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (G : Plane k)
    (hG : aeval ![Polynomial.X, (0 : Polynomial k)] G = Polynomial.X^(r-1))
    (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
    (a b : A) (ha : e (MvPolynomial.C (u k m)) = MvPolynomial.C a) (hb : e (MvPolynomial.C (v m Polynomial.X G)) = MvPolynomial.C b) :
    ∃ φ : Three k ≃ₐ[k] A, φ (u k m) = a ∧ φ (v m Polynomial.X G) = b :=
  Relative.monomialResidue m r n hm hr G hG e a b ha hb

theorem monomialSlice : type_of% @KorasRussell.Relative.monomialSlice.{u} :=
  @KorasRussell.Relative.monomialSlice.{u}

open MvPolynomial Relative.Model in
theorem freudenburgSlice (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] :
    let R := MvPolynomial (Fin 3) k
    let u : R := X 0 * X 2 - X 1^2
    let v : R := X 2*u^2 + 2*X 0^2*X 1*u + X 0^5
    ∀ (D : Derivation k (Polynomial R) (Polynomial R)) (s : Polynomial R),
      (∀ a, ∃ n : ℕ, D^[n] a = 0) → D s = 1 → D (Polynomial.C u) = 0 →
      D (Polynomial.C v) = 0 →
    ∃ φ : Polynomial R ≃ₐ[k] Polynomial R,
      φ Polynomial.X = s ∧ φ (Polynomial.C u) = Polynomial.C u ∧
      φ (Polynomial.C v) = Polynomial.C v ∧
      ∀ p, D (φ p) = φ (Polynomial.derivative p) :=
  Relative.freudenburgSlice k

theorem markedDouble (k : Type*) [Field k] [CharZero k] (q : ℕ) (hq : Odd q) :
    ∃ e : MvPolynomial (Fin 2) (KR k 2 1 2) ≃ₐ[k] MvPolynomial (Fin 2) (KR k 2 q 2),
      e (MvPolynomial.C (KR.t k 2 1 2)) = MvPolynomial.C (KR.t k 2 q 2) ∧
      MvPolynomial.C (KR.t k 2 q 2) ∣ e (MvPolynomial.C (KR.x k 2 1 2)) - MvPolynomial.C (KR.x k 2 q 2) ∧
      MvPolynomial.C (KR.t k 2 q 2) ∣ e (MvPolynomial.C (KR.y k 2 1 2)) - MvPolynomial.C (KR.y k 2 q 2) ∧
      MvPolynomial.C (KR.t k 2 q 2) ∣ e (MvPolynomial.C (KR.z k 2 1 2)) - MvPolynomial.C (KR.z k 2 q 2) :=
  oddDoubleCylinder k q hq

theorem doubleOverLine : type_of% @KorasRussell.oddDoubleOverLine :=
  @KorasRussell.oddDoubleOverLine

theorem punctured : type_of% @KorasRussell.puncturedComparison :=
  @KorasRussell.puncturedComparison

theorem localizes : type_of% @KorasRussell.localizedTransition :=
  @KorasRussell.localizedTransition

theorem family : type_of% @KorasRussell.oddPolynomial :=
  @KorasRussell.oddPolynomial

theorem cubic : type_of% @KorasRussell.russellCubic :=
  @KorasRussell.russellCubic

theorem higher : type_of% @KorasRussell.oddPolynomialHigher :=
  @KorasRussell.oddPolynomialHigher

theorem threshold : type_of% @KorasRussell.stabilizationThreshold :=
  @KorasRussell.stabilizationThreshold

theorem complexityTwo : type_of% @KorasRussell.Actions.complexity_two :=
  @KorasRussell.Actions.complexity_two

theorem fixedExponent : type_of% @KorasRussell.Actions.fixed_odd :=
  @KorasRussell.Actions.fixed_odd

theorem varyingOdd : type_of% @KorasRussell.Actions.varying_odd :=
  @KorasRussell.Actions.varying_odd

theorem exactThreshold : type_of% @KorasRussell.Actions.at_threshold :=
  @KorasRussell.Actions.at_threshold

theorem classifyActions : type_of% @KorasRussell.Actions.classification :=
  @KorasRussell.Actions.classification

theorem tangentPeriods : type_of% @KorasRussell.Actions.periods :=
  @KorasRussell.Actions.periods

theorem tangentCharacters : type_of% @KorasRussell.Actions.tangent_weights :=
  @KorasRussell.Actions.tangent_weights

theorem cyclicEquations : type_of% @KorasRussell.Actions.cyclic_fixed :=
  @KorasRussell.Actions.cyclic_fixed

theorem orbitIdeal : type_of% @KorasRussell.Actions.Action.orbit_ideal :=
  @KorasRussell.Actions.Action.orbit_ideal

theorem orbitDimension : type_of% @KorasRussell.Actions.Action.orbit_dimension :=
  @KorasRussell.Actions.Action.orbit_dimension

theorem linearChanges : type_of% @KorasRussell.Actions.Action.linearizable_iff :=
  @KorasRussell.Actions.Action.linearizable_iff

theorem dimensionDomain : type_of% @KorasRussell.Actions.dimension_domain :=
  @KorasRussell.Actions.dimension_domain

open Deformations MvPolynomial in
theorem deformedCylinder {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (p q d e : ℕ) (Q P : Trio k) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hQ : originValue Q ≠ 0) :
    (∃ φ : Polynomial (Deformations.Base p q e P) ≃ₐ[k] Polynomial (Deformations.Base p q d Q),
        φ (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q)) ↔
      ∃ c : k, c ≠ 0 ∧
        at3 P 0 (MvPolynomial.C c^q*MvPolynomial.X 0) (MvPolynomial.C c^p*MvPolynomial.X 1) - MvPolynomial.C c^(p*q)*at3 Q 0 (MvPolynomial.X 0) (MvPolynomial.X 1)
          ∈ (Ideal.span {MvPolynomial.X 0^(p-1), MvPolynomial.X 1^(q-1)} : Ideal (Plane k)) :=
  Deformations.classification p q d e Q P hp hq hc hd he hQ

open Deformations MvPolynomial in
theorem deformedStable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (p q d e : ℕ) (Q P : Trio k) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hQ : originValue Q ≠ 0) (m : ℕ) (hm : 0 < m) :
    (∃ φ : MvPolynomial (Fin m) (Deformations.Base p q e P) ≃ₐ[k] MvPolynomial (Fin m) (Deformations.Base p q d Q),
        φ (MvPolynomial.C (x p q e P)) = MvPolynomial.C (x p q d Q)) ↔ ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c :=
  Deformations.stable_classification p q d e Q P hp hq hc hd he hQ m hm

theorem deformedLine : type_of% @KorasRussell.Deformations.over_axis :=
  @KorasRussell.Deformations.over_axis

open Deformations MvPolynomial in
theorem deformedNecessary {k : Type*} [Field k] {p q d e m : ℕ} {P Q : Trio k} [IsAlgClosed k]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e)
    (E : Deformations.Stabilized p q e P m ≃ₐ[k] Deformations.Stabilized p q d Q m)
    (hE : E (MvPolynomial.C (x p q e P)) = MvPolynomial.C (x p q d Q)) :
    ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c :=
  Deformations.necessary hp hq hc hd he E hE

theorem deformedSufficient : type_of% @KorasRussell.Deformations.sufficient :=
  @KorasRussell.Deformations.sufficient

open Deformations MvPolynomial in
theorem cubicPencil {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    (a b : k) (d e m : ℕ) (hd : 2 ≤ d) (he : 2 ≤ e) (hm : 0 < m) :
    (∃ φ : Deformations.Stabilized 2 3 e (pencil b) m ≃ₐ[k] Deformations.Stabilized 2 3 d (pencil a) m,
      φ (MvPolynomial.C (x 2 3 e (pencil b))) = MvPolynomial.C (x 2 3 d (pencil a))) ↔ a^3 = b^3 :=
  Deformations.pencil_classification a b d e m hd he hm

theorem cylinderXNotSeparated : type_of% @KorasRussell.cylinderXNotSeparated.{u} :=
  @KorasRussell.cylinderXNotSeparated.{u}

theorem cylinderXNotTranslated : type_of% @KorasRussell.cylinderXNotTranslated.{u} :=
  @KorasRussell.cylinderXNotTranslated.{u}

theorem cylinderXNotPower : type_of% @KorasRussell.cylinderXNotPower.{u} :=
  @KorasRussell.cylinderXNotPower.{u}

theorem cylinderXNotShiftedPower : type_of% @KorasRussell.cylinderXNotShiftedPower.{u} :=
  @KorasRussell.cylinderXNotShiftedPower.{u}

theorem cylinderXNotLowMonic : type_of% @KorasRussell.cylinderXNotLowMonic.{u} :=
  @KorasRussell.cylinderXNotLowMonic.{u}

theorem cylinderXQuadratic : type_of% @KorasRussell.cylinderXQuadratic.{u} :=
  @KorasRussell.cylinderXQuadratic.{u}

theorem sliceXNotSeparated : type_of% @KorasRussell.sliceXNotSeparated.{u} :=
  @KorasRussell.sliceXNotSeparated.{u}

theorem kernelAxis : type_of% @KorasRussell.kernelAxis.{u} :=
  @KorasRussell.kernelAxis.{u}

theorem coordinateLeading : type_of% @KorasRussell.coordinateLeading.{u} :=
  @KorasRussell.coordinateLeading.{u}

theorem baseNotCoordinate : type_of% @KorasRussell.baseNotCoordinate.{u} :=
  @KorasRussell.baseNotCoordinate.{u}

theorem coordinateSlopeVanishes : type_of% @KorasRussell.coordinateSlopeVanishes.{u} :=
  @KorasRussell.coordinateSlopeVanishes.{u}

theorem coordinateSlope : type_of% @KorasRussell.coordinateSlope.{u} :=
  @KorasRussell.coordinateSlope.{u}

theorem coordinateResiduePole : type_of% @KorasRussell.coordinateResiduePole.{u} :=
  @KorasRussell.coordinateResiduePole.{u}

theorem coordinateConstantPole : type_of% @KorasRussell.coordinateConstantPole.{u} :=
  @KorasRussell.coordinateConstantPole.{u}

theorem pellGenerator : type_of% @KorasRussell.Discriminant.pell_generator :=
  @KorasRussell.Discriminant.pell_generator

theorem tensor_unit_pure : type_of% @KorasRussell.PolynomialCover.Curves.tensor_unit_pure :=
  @KorasRussell.PolynomialCover.Curves.tensor_unit_pure

theorem tensor_domain : type_of% @KorasRussell.PolynomialCover.Curves.tensor_domain :=
  @KorasRussell.PolynomialCover.Curves.tensor_domain

theorem algebraicDegree : type_of% @KorasRussell.PolynomialCover.Curves.algebraic_degree :=
  @KorasRussell.PolynomialCover.Curves.algebraic_degree

theorem quadraticPart : type_of% @KorasRussell.PolynomialCover.Curves.quadratic_part :=
  @KorasRussell.PolynomialCover.Curves.quadratic_part

theorem cylinderXCoefficients : type_of% @KorasRussell.cylinderXCoefficients.{u} :=
  @KorasRussell.cylinderXCoefficients.{u}

theorem complexCylinders : type_of% @KorasRussell.ComplexResults.relativeCylinders :=
  @KorasRussell.ComplexResults.relativeCylinders

theorem complexSeparated : type_of% @KorasRussell.ComplexResults.firstFunction :=
  @KorasRussell.ComplexResults.firstFunction

theorem complexFactorial : type_of% @KorasRussell.ComplexResults.complexCover :=
  @KorasRussell.ComplexResults.complexCover

end KorasRussell.Results
