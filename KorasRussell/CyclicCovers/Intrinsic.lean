module

public import KorasRussell.CyclicCovers.BaseChange
public import KorasRussell.CyclicCovers.Factorial
public import Mathlib.Algebra.Ring.Hom.InjSurj

/-!
# Factoriality on the original ring and its intrinsic covers

These results can be transported through any algebraic change of coordinates.
In particular, a polynomial decomposition of a cylinder need not come from
the presentation used to prove factoriality.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

section Transport

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

/-- Changing the original algebra by an isomorphism carrying the marked
function to another marked function identifies the two base changes. -/
def Pullback.congr (Q : K[X]) {x : A} {y : B} (e : A ≃ₐ[K] B) (he : e x = y) :
    Pullback Q x ≃ₐ[K] Pullback Q y :=
  AdjoinRoot.mapAlgEquiv e _ _ (by
    rw [Polynomial.map_sub, Polynomial.map_map, map_C]
    have hcomp : (RingHomClass.toRingHom e).comp (algebraMap K A) = algebraMap K B :=
      RingHom.ext e.commutes
    rw [hcomp]
    change Associated (_ - C (e x)) _
    rw [he])

@[simp] theorem Pullback.congr_parameter (Q : K[X]) {x : A} {y : B}
    (e : A ≃ₐ[K] B) (he : e x = y) :
    Pullback.congr Q e he (Pullback.parameter Q x) = Pullback.parameter Q y := by
  rw [Pullback.congr, Pullback.parameter, AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]
  rfl

theorem transfer {x : A} {y : B} (e : A ≃ₐ[K] B) (he : e x = y)
    (h : IsDomain A ∧ UniqueFactorizationMonoid A ∧
      (∀ a : A, IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K A c = a) ∧
      ∀ α : K, Prime (x - algebraMap K A α)) :
    IsDomain B ∧ UniqueFactorizationMonoid B ∧
      (∀ b : B, IsUnit b ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K B c = b) ∧
      ∀ α : K, Prime (y - algebraMap K B α) := by
  obtain ⟨hd, hf, hu, hp⟩ := h
  refine ⟨Function.Injective.isDomain e.symm e.symm.injective,
    e.toMulEquiv.uniqueFactorizationMonoid hf, fun b ↦ ?_, fun α ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective b
    simp only [MulEquiv.isUnit_map, hu, ← e.commutes, e.injective.eq_iff]
  · have := (MulEquiv.prime_iff e).mpr (hp α)
    rwa [map_sub, he, e.commutes] at this

theorem transfer_pullback {x : A} {y : B} (e : A ≃ₐ[K] B) (he : e x = y) (Q : K[X])
    (h : IsDomain (Pullback Q x) ∧ UniqueFactorizationMonoid (Pullback Q x) ∧
      (∀ a : Pullback Q x, IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback Q x) c = a) ∧
      ∀ α : K, Prime (Pullback.parameter Q x - algebraMap K (Pullback Q x) α)) :
    IsDomain (Pullback Q y) ∧ UniqueFactorizationMonoid (Pullback Q y) ∧
      (∀ b : Pullback Q y, IsUnit b ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback Q y) c = b) ∧
      ∀ α : K, Prime (Pullback.parameter Q y - algebraMap K (Pullback Q y) α) :=
  transfer (Pullback.congr Q e he) (Pullback.congr_parameter Q e he) h

end Transport

variable {K : Type*} [Field K] [IsAlgClosed K] (p q d k : ℕ)

/-- Domain, unique factorization, units and prime fibres on the original
four-variable hypersurface quotient. -/
theorem kr_factoriality (K : Type*) [Field K] [IsAlgClosed K] (p q d : ℕ)
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) :
    IsDomain (KR K p q d) ∧ UniqueFactorizationMonoid (KR K p q d) ∧
      (∀ a : KR K p q d, IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K (KR K p q d) c = a) ∧
      ∀ α : K, Prime (KR.x K p q d - algebraMap K (KR K p q d) α) := by
  refine transfer (specialization K p q d).symm
    ((specialization K p q d).symm_apply_eq.mpr (specialization_x K p q d).symm)
    ⟨domain q d hp X_ne_zero, factorial hp hc hd X_ne_zero, scalar_units hp hc hd X_ne_zero, ?_⟩
  intro α
  have H := fibre_prime α hp hc hd (X_ne_zero (R := K))
  rw [map_sub] at H
  exact H

/-- Stability of the conclusions for the original ring with any number
of free variables. -/
theorem base_factoriality (K : Type*) [Field K] [IsAlgClosed K] (p q d k : ℕ)
    (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) :
    IsDomain (Base K p q d k) ∧ UniqueFactorizationMonoid (Base K p q d k) ∧
      (∀ a : Base K p q d k, IsUnit a ↔
        ∃ c : K, c ≠ 0 ∧ algebraMap K (Base K p q d k) c = a) ∧
      ∀ α : K, Prime (marked K p q d k - algebraMap K (Base K p q d k) α) := by
  let e := MvPolynomial.mapAlgEquiv (Fin k) (specialization K p q d)
  have he : e (marked K p q d k) = u p q d X k := by
    change MvPolynomial.map (specialization K p q d).toRingEquiv.toRingHom
      (MvPolynomial.C (KR.x K p q d)) = _
    rw [MvPolynomial.map_C]
    exact congrArg MvPolynomial.C (specialization_x K p q d)
  exact transfer (K := K) (A := Stabilized p q d (X : K[X]) k) (B := Base K p q d k)
    (x := u p q d X k) (y := marked K p q d k) e.symm (e.symm_apply_eq.mpr he.symm)
    (universal_factoriality p q d X k hp hc hd X_ne_zero)

/-- Unique factorization and the complete unit group in the cover
`B[u]/(Q(u)-x)`, together with primality of each `u-α`. -/
theorem pullback_factoriality (Q : K[X]) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (hQ : Q ≠ 0) :
    IsDomain (Pullback Q (marked K p q d k)) ∧
    UniqueFactorizationMonoid (Pullback Q (marked K p q d k)) ∧
    (∀ a : Pullback Q (marked K p q d k), IsUnit a ↔
      ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback Q (marked K p q d k)) c = a) ∧
    ∀ α : K, Prime (Pullback.parameter Q (marked K p q d k) -
      algebraMap K (Pullback Q (marked K p q d k)) α) :=
  transfer (baseChangeEquiv p q d k Q) (baseChangeEquiv_u p q d k Q)
    (universal_factoriality p q d Q k hp hc hd hQ)

/-- The same theorem in any isomorphic presentation of the marked ring. -/
theorem pullback_of_equiv {B : Type*} [CommRing B] [Algebra K B]
    (e : Base K p q d k ≃ₐ[K] B) {x : B} (he : e (marked K p q d k) = x)
    (Q : K[X]) (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d) (hQ : Q ≠ 0) :
    IsDomain (Pullback Q x) ∧ UniqueFactorizationMonoid (Pullback Q x) ∧
    (∀ a : Pullback Q x, IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback Q x) c = a) ∧
    ∀ α : K, Prime (Pullback.parameter Q x - algebraMap K (Pullback Q x) α) :=
  transfer_pullback e he Q (pullback_factoriality p q d k Q hp hc hd hQ)

end KorasRussell.PolynomialCover
