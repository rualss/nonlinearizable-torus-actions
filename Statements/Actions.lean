module

public import KorasRussell.Actions.Main

/-!
# Affine-space actions of complexity two

The main comparison is unconditional. The chart and stabilization
level occur only in the more specific assertions about the construction.
The two conjugacy predicates allow reparametrization and compare the
actual images, respectively.
-/

public section
namespace KorasRussell.Results

open Actions MvPolynomial

theorem complexityTwo : ∀ n : ℕ, 5 ≤ n →
    n-3+1 = n-2 ∧
    ∃ ρ : ℕ → Action n (n-3),
      (∀ j, (ρ j).Regular ∧ (ρ j).Effective ∧ (ρ j).GenericallyFree ∧
        (ρ j).ComplexityTwo ∧ (ρ j).OrbitDimensions ∧ (∃! x, (ρ j).Fixed x) ∧
        (∀ (S : Type) [CommRing S] [Algebra ℂ S], ∃! x : Space n S, (ρ j).FixedOver x) ∧
        (ρ j).DisconnectedCyclic (2*(2*j+3)) ∧ (ρ j).CyclicSpectrum (2*(2*j+3)) ∧
        ¬ (ρ j).Linearizable) ∧
      ∀ a b, (ρ a).Conjugate (ρ b) ∨ (ρ a).ImagesConjugate (ρ b) → a = b :=
  complexity_two

theorem fixedExponent : ∀ q n : ℕ, Odd q → 3 ≤ q → 5 ≤ n →
    ∃ ρ : ℕ → Action n (n-3),
      (∀ j, (ρ j).NonlinearExample q ∧
        ∃ e : Chart q (j+2) n (n-3), ρ j = action e) ∧ Action.Separated ρ :=
  fixed_odd

theorem varyingOdd : ∀ n d : ℕ, 5 ≤ n → 2 ≤ d →
    ∃ ρ : ℕ → Action n (n-3),
      (∀ j, (ρ j).NonlinearExample (2*j+3) ∧
        ∃ e : Chart (2*j+3) d n (n-3), ρ j = action e) ∧ Action.Separated ρ :=
  varying_odd

theorem exactThreshold : ∀ q : ℕ, Odd q → 3 ≤ q →
    ∃ s : ℕ, (s = 1 ∨ s = 2) ∧
      (∀ d : ℕ, 2 ≤ d → ∀ r : ℕ, PolynomialAt ℂ (KR ℂ 2 q d) r ↔ s ≤ r) ∧
      ∀ n : ℕ, 3+s ≤ n → ∃ ρ : ℕ → Action n (n-3),
        (∀ j, (ρ j).NonlinearExample q ∧
          ∃ e : Chart q (j+2) n (n-3), ρ j = action e) ∧ Action.Separated ρ :=
  at_threshold

theorem classifyActions :
    ∀ {q d r s n m : ℕ} (e : Chart q d n m) (f : Chart r s n m),
    Odd q → 3 ≤ q → 2 ≤ d → Odd r → 3 ≤ r → 2 ≤ s →
      ((action e).Conjugate (action f) ↔ q = r ∧ d = s) ∧
      ((action e).ImagesConjugate (action f) ↔ q = r ∧ d = s) :=
  @classification

theorem tangentPeriods :
    ∀ {q d n m : ℕ} (e : Chart q d n m), Odd q → 3 ≤ q → 2 ≤ d → ∀ j : ℕ,
    (action e).TangentPeriod j ↔ j = 1 ∨ j = 2 ∨ j = q ∨ j = 2*q*(d-1) :=
  @periods

theorem tangentCharacters :
    ∀ {q d m : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] (hq : 2 ≤ q) (hd : 2 ≤ d)
      (g : Torus.GroupT m S) (v : Tangent m S),
      act (Torus.groupMap (TrivSqZeroExt.inlAlgHom ℂ S S) g) (infinitesimal hq hd v) =
        infinitesimal hq hd (diagonal q d g v) :=
  @tangent_weights

theorem cyclicEquations :
    ∀ {q d m : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] {a : ℂˣ},
      IsPrimitiveRoot a (2*q) → 2 ≤ q → 2 ≤ d → ∀ p : Model q d m S,
        act (constant S (a,1)) p = p ↔ p.1.z = 0 ∧ p.1.t = 0 :=
  @cyclic_fixed

theorem orbitIdeal : ∀ {n m : ℕ} (ρ : Action n m) (p : Space n ℂ),
    vanishingIdeal ℂ (ρ.orbit p) = RingHom.ker (aeval (R := ℂ) (ρ.orbitPoint p)).toRingHom :=
  @Action.orbit_ideal

theorem orbitDimension : ∀ {n m : ℕ} (ρ : Action n m) (p : Space n ℂ),
    Algebra.trdeg ℂ (ρ.orbitField p) = ↑(m+1) → ringKrullDim (ρ.OrbitRing p) = ↑(m+1) :=
  @Action.orbit_dimension

theorem linearChanges : ∀ {n m : ℕ} (ρ : Action n m), ρ.Linearizable ↔
    ∃ F G : Fin n → MvPolynomial (Fin n) ℂ,
      (∀ x : Space n ℂ, aeval (aeval x ∘ F) ∘ G = x) ∧
      (∀ x : Space n ℂ, aeval (aeval x ∘ G) ∘ F = x) ∧
      ∀ t : Torus.GroupT m ℂ, ∃ L : Space n ℂ →ₗ[ℂ] Space n ℂ,
        ∀ x : Space n ℂ, aeval (ρ.act t x) ∘ F = L (aeval x ∘ F) :=
  @Action.linearizable_iff

theorem dimensionDomain :
    ∀ (k B : Type) [Field k] [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
      {s : ℕ}, Algebra.trdeg k B = ↑s → ringKrullDim B = ↑s :=
  @dimension_domain

end KorasRussell.Results
