module

public import KorasRussell.CyclicCovers.Contact
public import KorasRussell.CyclicCovers.Intrinsic
public import KorasRussell.CyclicCovers.OpenSet
public import KorasRussell.CyclicCovers.Verticality
public import KorasRussell.Cylinders.Bases.MakarLimanov
public import KorasRussell.Cylinders.Bases.Nonpolynomial
public import KorasRussell.Cylinders.Cancellation
public import KorasRussell.Cylinders.Equivalence
public import KorasRussell.Derivations.CommonKernel
public import KorasRussell.Derivations.Directions.Interpretation
public import KorasRussell.Derivations.Directions.Quadrics
public import KorasRussell.Derivations.Flow
public import KorasRussell.Derivations.Generators
public import KorasRussell.Derivations.LocalSlice
public import KorasRussell.Derivations.Rank
public import KorasRussell.Discriminant.Pencil
public import KorasRussell.Stabilization.Elimination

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

end KorasRussell.Results
