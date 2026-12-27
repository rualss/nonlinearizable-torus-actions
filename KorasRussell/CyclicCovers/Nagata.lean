module

public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Iterating Nagata's criterion

If every irreducible of a parameter ring remains prime, one can descend
factoriality along localization at any nonzero parameter. At each step a
prime already inverted by another step is treated as a unit.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

universe u

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

/-- Nagata descent along a product of primes, with repetitions allowed. -/
theorem nagata {A : Type*} [CommRing A] [WfDvdMonoid A]
    (f : A →+* R) (hf : Function.Injective f) (hprime : ∀ a, Irreducible a → Prime (f a))
    (x : A) (hx : x ≠ 0)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away (f x) S],
      UniqueFactorizationMonoid S) :
    UniqueFactorizationMonoid R := by
  induction x using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hx rfl).elim
  | unit a hu =>
    have : IsLocalization.Away (f a) R :=
      IsLocalization.away_of_isUnit_of_bijective R (hu.map f) Function.bijective_id
    exact h R
  | mul a π ha hπ ih =>
    rw [map_mul] at h
    apply ih ha
    intro S _ _ _
    by_cases hunit : IsUnit (algebraMap R S (f π))
    · have := IsLocalization.Away.mul_of_isUnit' (f π) (f a) hunit
      exact h S
    have hne := (map_ne_zero_iff f hf).mpr ha
    have := IsLocalization.Away.isDomain S hne
    have := IsLocalization.isNoetherianRing (Submonoid.powers (f a)) S inferInstance
    have hi := IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
    have hπ' : Prime (algebraMap R S (f π)) :=
      (IsLocalization.toLocalizationMap (Submonoid.powers (f a)) S).map_prime (hprime π hπ)
        ((map_ne_zero_iff _ hi).mpr (hprime π hπ).ne_zero) hunit
    exact (UniqueFactorizationMonoid.iff_localizationAway_of_prime hπ').mpr
      (h (Localization.Away (algebraMap R S (f π))))

/-- Primality of every linear fibre implies primality of the image
of every irreducible parameter polynomial. -/
theorem prime_map_irreducible {K B : Type*} [Field K] [IsAlgClosed K] [CommRing B]
    (f : K[X] →+* B) (hprime : ∀ α : K, Prime (f (X - C α)))
    (a : K[X]) (ha : Irreducible a) : Prime (f a) := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root a (degree_pos_of_irreducible ha).ne'
  have hassoc := (irreducible_X_sub_C α).associated_of_dvd ha (dvd_iff_isRoot.mpr hα)
  exact (hassoc.map f).prime (hprime α)

/-- It suffices to check the linear factors over an algebraically closed field. -/
theorem nagata_polynomial {K : Type*} [Field K] [IsAlgClosed K]
    (f : K[X] →+* R) (hf : Function.Injective f) (hprime : ∀ α : K, Prime (f (X - C α)))
    (Q : K[X]) (hQ : Q ≠ 0)
    (h : ∀ (S : Type u) [CommRing S] [Algebra R S] [IsLocalization.Away (f Q) S],
      UniqueFactorizationMonoid S) :
    UniqueFactorizationMonoid R :=
  nagata f hf (prime_map_irreducible f hprime) Q hQ h

end KorasRussell.PolynomialCover
