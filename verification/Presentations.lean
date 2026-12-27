module

import KorasRussell

/-!
Direct checks of the shared definitions in the comparison statements.
These use the ambient polynomial rings and principal ideals explicitly.
In particular the marked classes, exponents, coefficients and variables
cannot be changed merely by editing a shared abbreviation.
-/

open KorasRussell
open KorasRussell.PolynomialCover

section Quotient

open MvPolynomial

variable (k : Type*) [CommRing k] (p q d m : ℕ)

example : KR k p q d = (MvPolynomial (Fin 4) k ⧸
    Ideal.span {(X 0 + X 0 ^ d * X 1 + X 2 ^ p + X 3 ^ q : MvPolynomial (Fin 4) k)}) := rfl

example : KR.x k p q d = Ideal.Quotient.mk _ (X 0) := rfl
example : KR.y k p q d = Ideal.Quotient.mk _ (X 1) := rfl
example : KR.z k p q d = Ideal.Quotient.mk _ (X 2) := rfl
example : KR.t k p q d = Ideal.Quotient.mk _ (X 3) := rfl

example : marked k p q d m = C (Ideal.Quotient.mk _ (X 0)) := rfl

example : PolynomialAt k (KR k p q d) m =
    Nonempty (MvPolynomial (Fin m) (KR k p q d) ≃ₐ[k] MvPolynomial (Fin (m+3)) k) := rfl

example : axisPolynomial k p d =
    -(X 0 + X 0 ^ d * X 1 + X 2 ^ p : MvPolynomial (Fin 3) k) := rfl

example (x : KR k p q d) (P : Polynomial k) :
    letI := lineAlgebra k x
    algebraMap (Polynomial k) (KR k p q d) P = Polynomial.aeval x P := rfl

end Quotient

section BaseChange

open Polynomial

variable {K : Type*} [CommRing K] (Q : K[X]) (p q d m : ℕ)

example : Stabilized p q d Q m =
    MvPolynomial (Fin m) (AdjoinRoot
      (C (MvPolynomial.C Q ^ d) * X +
        C (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ q + MvPolynomial.C Q) :
          Polynomial (MvPolynomial (Fin 2) K[X]))) := rfl

example : u p q d Q m = MvPolynomial.C (AdjoinRoot.of _ (MvPolynomial.C X)) := rfl

variable {B : Type*} [CommRing B] [Algebra K B] (x : B)

example : Pullback Q x = (Polynomial B ⧸ Ideal.span {Q.map (algebraMap K B) - C x}) := rfl
example : Pullback.parameter Q x = Ideal.Quotient.mk _ X := rfl
example (b : B) : Pullback.base Q x b = Ideal.Quotient.mk _ (C b) := rfl

example (D : Derivation K B B) : LND.LocallyNilpotent D ↔ ∀ b : B, ∃ n : ℕ, D^[n] b = 0 :=
  Iff.rfl
example (D : Derivation K B B) : x ∈ LND.constants D ↔ D x = 0 := Iff.rfl

end BaseChange

section Locus

open MvPolynomial

variable {K T : Type*} [Field K] [CommRing T] [Algebra K T] {p q d m : ℕ}

example (e : Base K p q d m ≃ₐ[K] Polynomial T) :
    locusIn e = (Ideal.span {C (KR.x K p q d), C (KR.z K p q d), C (KR.t K p q d)} :
      Ideal (MvPolynomial (Fin m) (KR K p q d))).map e.toRingEquiv.toRingHom := rfl

example (e : Base K p q d m ≃ₐ[K] Polynomial T)
    (h : ((locusIn e).comap Polynomial.C).map Polynomial.C = locusIn e) :
    ∃ J : Ideal T, J.map Polynomial.C = locusIn e :=
  ⟨_, h⟩

end Locus

section Brackets

open LND

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B] (D E : Derivation K B B)

example (a : B) : a ∈ common D E ↔ D a = 0 ∧ E a = 0 := Iff.rfl
example : dependentBracket D E ↔ ¬LinearIndependent B ![D, E, ⁅D,E⁆] := Iff.rfl
example : bracketRank D E = Module.rank B (Submodule.span B
    ({D, E, ⁅D,E⁆, ⁅D,⁅D,E⁆⁆, ⁅E,⁅D,E⁆⁆} : Set (Derivation K B B))) := rfl

open Directions MvPolynomial

example (v : Fin 4 → K) (j : Fin 4) : direction v (X j) = C (v j) :=
  mkDerivation_X _ _ _

example (U V : VectorField K) (i j l : Fin 4) :
    minor U V i j l =
      Matrix.det !![U (X i), U (X j), U (X l);
        V (X i), V (X j), V (X l); ⁅U,V⁆ (X i), ⁅U,V⁆ (X j), ⁅U,V⁆ (X l)] := rfl

example (U : VectorField K) :
    equations U = Ideal.span {p | ∃ (i j l : Fin 4) (m : Fin 4 →₀ ℕ),
      p = (minor (change (C : K →+* Space K) U) (direction X) i j l).coeff m} := rfl

end Brackets

section MarkedPair

open MvPolynomial KorasRussell.Relative.Model
variable {k : Type*} [CommRing k] (m r : ℕ) (F : Polynomial k) (G : Plane k)

example : u k m = X 0 * X 2 - X 1 ^ m := rfl
example : s m F G = X 0 * aeval ![X 0,u k m] G + Polynomial.aeval (u k m) F * X 1 := rfl
example : speed m F G = Polynomial.aeval (u k m) F * v m F G := rfl
example : OpenThree m F G =
    Localization.Away (Polynomial.aeval (u k m) F * v m F G) := rfl

example (hr : 2 ≤ r) :
    X 0 * v m (Polynomial.X : Polynomial k) (X 0 ^ (r-1)) =
      (X 0 ^ r + u k m * X 1)^m + u k m ^ (m+1) := by
  rw [polynomialPair, Polynomial.aeval_X]
  simp only [s, middle, map_pow, aeval_X, Polynomial.aeval_X]
  change (X 0 * X 0 ^ (r-1) + u k m * X 1)^m + u k m * u k m ^ m = _
  rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r), pow_succ' (u k m)]

end MarkedPair

section Factors

open Polynomial Splitting KorasRussell.Discriminant
variable {k T : Type*} [Field k] [CommRing T] [Algebra k T] (Q : k[X]) (g : T[X]) (f : T)

example : SquareMod g f ↔ IsSquare (g.map
    ((algebraMap (T ⧸ Ideal.span {f}) (FractionRing (T ⧸ Ideal.span {f}))).comp
      (Ideal.Quotient.mk _))) := Iff.rfl
example : Pell g ↔ ∃ U V : (FractionRing T)[X], V ≠ 0 ∧
    U^2 - g.map (algebraMap T _) * V^2 = 1 := Iff.rfl
example : NormSolution k g f ↔ ∃ (U V : T[X]) (c : k), V ≠ 0 ∧ c ≠ 0 ∧
    U^2 - g*V^2 = C (algebraMap k T c * f) := Iff.rfl

example : fibreCount Q g f =
    Nat.card {p : (FractionRing (T[X] ⧸ Ideal.span {C f}))[X] |
      p.Monic ∧ Irreducible p ∧ p ∣
        (Q.map (algebraMap k T[X]) - C g).map (residue (C f))} := rfl

example : branchCount Q g =
    Nat.card {p : (FractionRing T)[X] | p.Monic ∧ Irreducible p ∧ p ∣
      C (algebraMap k (FractionRing T) Q.leadingCoeff) * X^Nat.gcd Q.natDegree g.natDegree -
        C (algebraMap T _ g.leadingCoeff)} := rfl

example : GenericCover Q g =
    AdjoinRoot ((Q.map (algebraMap k (FractionRing T))).map C -
      C (g.map (algebraMap T (FractionRing T)))) := rfl

end Factors

section Gluing

variable {A R : Type*} [CommRing A] [CommRing R] (x : A) (f : A →+* R)

example : Gluing.Covers (f x) f ↔ ∀ b : R, ∃ (m : ℕ) (a : A), f a = f x ^ m * b :=
  Iff.rfl

example : Gluing.Closed x f ↔ (∀ a, f x ∣ f a → x ∣ a) ∧ (∀ b, ∃ a, f x ∣ b - f a) :=
  Gluing.closed_iff x f

end Gluing

section Russell

open MvPolynomial
namespace DirectCylinder

noncomputable section

/-- Literal presentation, independent of the model used by the construction. -/
def relation (d q : ℕ) : MvPolynomial (Fin 4) ℂ :=
  X 0 + X 0 ^ d * X 1 + X 2 ^ 2 + X 3 ^ q

abbrev R (d q : ℕ) := MvPolynomial (Fin 4) ℂ ⧸ Ideal.span {relation d q}

def c (q : ℕ) (i : Fin 4) : MvPolynomial (Fin 2) (R 2 q) :=
  C (Ideal.Quotient.mk (Ideal.span {relation 2 q}) (X i))

example : Nonempty (MvPolynomial (Fin 2) (R 2 3) ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  KorasRussell.russellCubic

example (q d : ℕ) (hq : Odd q) (hd : 2 ≤ d) :
    Nonempty (MvPolynomial (Fin 2) (R d q) ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  KorasRussell.oddPolynomial ℂ q d hq hd

/-- Check the structural homomorphism of the line and all three congruences
without using the predicates describing a step of the construction. -/
example (q : ℕ) (hq : Odd q) :
    ∃ φ : MvPolynomial (Fin 2) (R 2 1) ≃ₐ[ℂ] MvPolynomial (Fin 2) (R 2 q),
      φ.toAlgHom.comp (Polynomial.aeval (R := ℂ) (c 1 3)) = Polynomial.aeval (c q 3) ∧
      ∀ i : Fin 4, i ≠ 3 → φ (c 1 i) - c q i ∈ Ideal.span {c q 3} := by
  obtain ⟨φ,ht,hx,hy,hz⟩ := KorasRussell.oddDoubleCylinder ℂ q hq
  refine ⟨φ, ?_, ?_⟩
  · apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, Polynomial.aeval_X, Polynomial.aeval_X]
    exact ht
  · intro i hi
    rw [Ideal.mem_span_singleton]
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact (hi rfl).elim

example (q : ℕ) : Stable.t ℂ q = c q 3 := rfl
example (q : ℕ) : Stable.xyz ℂ q 0 = c q 0 := rfl
example (q : ℕ) : Stable.xyz ℂ q 1 = c q 1 := rfl
example (q : ℕ) : Stable.xyz ℂ q 2 = c q 2 := rfl

end
end DirectCylinder
end Russell

namespace DirectActions

open MvPolynomial KorasRussell.Actions
noncomputable section

abbrev T (m : ℕ) (R : Type) [CommRing R] := Rˣ × (Fin m → Rˣ)
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ

variable {n m q d : ℕ} (A B : Action n m) {R : Type} [CommRing R] [Algebra ℂ R]

example (g h : T m R) (x : Fin n → R) :
    A.act 1 x = x ∧ A.act (g*h) x = A.act g (A.act h x) :=
  ⟨A.identity x,A.mult g h x⟩

example : A.Effective ↔ ∀ {S : Type} [CommRing S] [Algebra ℂ S] (t : T m S),
    (∀ p : Fin n → S, A.act t p = p) → t = 1 := Iff.rfl

example : A.GenericallyFree ↔ ∃ f : P n, (∃ x : Fin n → ℂ, aeval x f ≠ 0) ∧
    ∀ {S : Type} [CommRing S] [Algebra ℂ S] (x : Fin n → S), IsUnit (aeval x f) →
      ∀ ⦃g h : T m S⦄, A.act g x = A.act h x → g = h := Iff.rfl

example : A.OrbitDimensions ↔ ∃ f : P n, (∃ x : Fin n → ℂ, aeval x f ≠ 0) ∧
    ∀ x : Fin n → ℂ, aeval x f ≠ 0 →
      let I := vanishingIdeal ℂ (Set.range fun t : T m ℂ => A.act t x)
      ringKrullDim (P n ⧸ I) = ↑(m+1) ∧
      ringKrullDim (P n ⧸ I) + 2 = ringKrullDim (P n) := Iff.rfl

example (x : Fin n → ℂ) : A.Fixed x ↔ ∀ g : T m ℂ, A.act g x = x := Iff.rfl

example : A.Conjugate B ↔
    ∃ (J : Change n) (α : T m ℂ ≃* T m ℂ), ∀ g p,
      J.app (A.act g p) = B.act (α g) (J.app p) := Iff.rfl

example : A.ImagesConjugate B ↔
    ∃ J : Change n,
      (∀ g : T m ℂ, ∃ h : T m ℂ, ∀ x, J.app (A.act g x) = B.act h (J.app x)) ∧
      (∀ h : T m ℂ, ∃ g : T m ℂ, ∀ x, J.app (A.act g x) = B.act h (J.app x)) := Iff.rfl

example (g : T m R) (p : Fin n → R) (i : Option (Fin m)) :
    arguments g p (.inl (.inl i)) = ↑(i.elim g.1 g.2) ∧
    arguments g p (.inl (.inr i)) = (↑(i.elim g.1 g.2)⁻¹ : R) ∧
    ∀ j, arguments g p (.inr j) = p j := ⟨rfl,rfl,fun _ => rfl⟩

example (e : Chart q d n m) (g : T m R) (x : Fin n → R) :
    let p := chart e x
    let y := chart e ((action e).act g x)
    y.1.x = (↑(g.1 ^ (2*(q:ℤ))) : R) * p.1.x ∧
    y.1.y = (↑(g.1 ^ (-(2*(q:ℤ)*(d-1)))) : R) * p.1.y ∧
    y.1.z = (↑(g.1 ^ (q:ℤ)) : R) * p.1.z ∧
    y.1.t = (↑(g.1 ^ (2:ℤ)) : R) * p.1.t ∧
    ∀ i, y.2 i = (g.2 i : R) * p.2 i := by
  dsimp only
  rw [chart_act]
  exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩

example (g : T m ℂ) :
    A.FixedRing g = (P n ⧸ Ideal.span (Set.range (fun i : Fin n =>
      A.act (Torus.groupMap (Algebra.ofId ℂ (P n)) g) X i - X i))) := rfl

/-- Direct test on affine space with the dimension bound, a literal
vanishing ideal and all polynomial coordinate systems. -/
example (n : ℕ) (hn : 5 ≤ n) :
    ∃ ρ : ℕ → Action n (n-3),
      (∀ i, (ρ i).Regular ∧ (ρ i).Effective ∧ (ρ i).GenericallyFree ∧
        (∃! x : Fin n → ℂ, ∀ g : T (n-3) ℂ, (ρ i).act g x = x) ∧
        (∃ f : P n, (∃ x : Fin n → ℂ, aeval x f ≠ 0) ∧
          ∀ x : Fin n → ℂ, aeval x f ≠ 0 →
            ringKrullDim (P n ⧸ vanishingIdeal ℂ
              (Set.range fun g : T (n-3) ℂ => (ρ i).act g x)) = ↑(n-2)) ∧
        (∃ g : T (n-3) ℂ, IsPrimitiveRoot g (2*(2*i+3)) ∧
          ¬ PreconnectedSpace (PrimeSpectrum ((ρ i).FixedRing g))) ∧
        ¬ ∃ F G : Fin n → P n,
          (∀ x : Fin n → ℂ, aeval (aeval x ∘ F) ∘ G = x) ∧
          (∀ x : Fin n → ℂ, aeval (aeval x ∘ G) ∘ F = x) ∧
          ∀ t : T (n-3) ℂ, ∃ L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ),
            ∀ x : Fin n → ℂ, aeval ((ρ i).act t x) ∘ F = L (aeval x ∘ F)) ∧
      ∀ i j (F G : Fin n → P n),
        (∀ x : Fin n → ℂ, aeval (aeval x ∘ F) ∘ G = x) →
        (∀ x : Fin n → ℂ, aeval (aeval x ∘ G) ∘ F = x) →
        (∀ a : T (n-3) ℂ, ∃ b : T (n-3) ℂ, ∀ x : Fin n → ℂ,
          aeval ((ρ i).act a x) ∘ F = (ρ j).act b (aeval x ∘ F)) →
        (∀ b : T (n-3) ℂ, ∃ a : T (n-3) ℂ, ∀ x : Fin n → ℂ,
          aeval ((ρ i).act a x) ∘ F = (ρ j).act b (aeval x ∘ F)) → i = j := by
  obtain ⟨hr,ρ,h,hsep⟩ := complexity_two n hn
  refine ⟨ρ,fun i => ?_,fun i j F G hl hr' ha hb =>
    hsep i j (Or.inr ⟨Change.ofPolynomial F G hl hr', ha, hb⟩)⟩
  obtain ⟨ha,hb,hc,-,⟨f,hf,hd⟩,hp,-,-,hg,hl⟩ := h i
  exact ⟨ha,hb,hc,hp,⟨f,hf,fun x hx => (hd x hx).1.trans (congrArg Nat.cast hr)⟩,
    hg,fun H => hl ((ρ i).linearizable_iff.mpr H)⟩

end
end DirectActions
