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
