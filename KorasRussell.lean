module

public import KorasRussell.Cylinders.Equivalence
public import KorasRussell.CyclicCovers.Intrinsic
public import KorasRussell.CyclicCovers.OpenSet
public import KorasRussell.Derivations.Flow
public import KorasRussell.Derivations.LocalSlice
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

end KorasRussell.Results
