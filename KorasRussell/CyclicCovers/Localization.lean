module

public import KorasRussell.CyclicCovers.Fibres
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Elimination after inverting the parameter polynomial

Clearing denominators inside the original quotient lets us identify the
localization using its defining universal property. These calculations are
independent of the multiplicities of roots.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

/-- A single linear relation with leading coefficient `r^d` suffices to
clear all denominators by powers of `r`. -/
theorem clear_linear {R : Type*} [CommRing R] (r b : R) (d : ℕ)
    (a : AdjoinRoot (C (r ^ d) * X + C b)) :
    ∃ (n : ℕ) (c : R), a * AdjoinRoot.of _ r ^ n = AdjoinRoot.of _ c := by
  let F := C (r ^ d) * X + C b
  have he : AdjoinRoot.root F * AdjoinRoot.of F r ^ d = AdjoinRoot.of F (-b) := by
    have hz : (C (r ^ d) * X + C b).eval₂ (AdjoinRoot.of F) (AdjoinRoot.root F) = 0 :=
      AdjoinRoot.eval₂_root F
    rw [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, map_pow, add_eq_zero_iff_eq_neg] at hz
    rw [map_neg, mul_comm, hz]
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective a
  induction g using Polynomial.induction_on with
  | C c => exact ⟨0, c, by rw [pow_zero, mul_one, AdjoinRoot.mk_C]⟩
  | add g h hg hh =>
    obtain ⟨m, u, hu⟩ := hg
    obtain ⟨n, v, hv⟩ := hh
    refine ⟨m + n, u * r ^ n + v * r ^ m, ?_⟩
    rw [map_add, add_mul, pow_add, ← mul_assoc, hu,
      mul_comm (_ ^ m) (_ ^ n), ← mul_assoc, hv,
      map_add, map_mul, map_mul, map_pow (AdjoinRoot.of _), map_pow (AdjoinRoot.of _)]
  | monomial n c ih =>
    obtain ⟨m, u, hu⟩ := ih
    refine ⟨m + d, u * (-b), ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, AdjoinRoot.mk_X, pow_add,
      mul_mul_mul_comm, hu, he, map_mul]

/-- A denominator clearing identity identifies the two localizations. -/
theorem localization_of_clear {R A S : Type*} [CommRing R] [CommRing A] [CommRing S]
    [Algebra R A] [Algebra A S] [Algebra R S] [IsScalarTower R A S]
    (r : R) [IsLocalization.Away (algebraMap R A r) S]
    (hi : Function.Injective (algebraMap R A))
    (h : ∀ a : A, ∃ (n : ℕ) (c : R),
      a * algebraMap R A r ^ n = algebraMap R A c) :
    IsLocalization.Away r S := by
  apply IsLocalization.Away.mk
  · rw [IsScalarTower.algebraMap_apply R A S]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro s
    obtain ⟨m, a, ha⟩ := IsLocalization.Away.surj (algebraMap R A r) s
    obtain ⟨n, c, hc⟩ := h a
    refine ⟨m + n, c, ?_⟩
    rw [IsScalarTower.algebraMap_apply R A S, pow_add, ← mul_assoc, ha,
      ← map_pow, ← map_mul, hc, IsScalarTower.algebraMap_apply R A S]
  · intro x y he
    rw [IsScalarTower.algebraMap_apply R A S, IsScalarTower.algebraMap_apply R A S] at he
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (algebraMap R A r) he
    exact ⟨n, hi (by rw [map_mul, map_mul, map_pow, hn])⟩

variable {K : Type*} [Field K] {p q d : ℕ} {Q : K[X]}

theorem clear (a : Coordinate p q d Q) :
    ∃ (n : ℕ) (c : Axes K),
      a * axis p q d Q Q ^ n = algebraMap (Axes K) (Coordinate p q d Q) c :=
  clear_linear (parameterMap K Q)
    (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ q + parameterMap K Q) d a

/-- Inverting `Q` gives exactly the polynomial ring in the three
independent coordinates localized at `Q`. -/
theorem localized (p q d : ℕ) (hQ : Q ≠ 0)
    (S : Type*) [CommRing S] [Algebra (Coordinate p q d Q) S]
    [Algebra (Axes K) S] [IsScalarTower (Axes K) (Coordinate p q d Q) S]
    [IsLocalization.Away (axis p q d Q Q) S] :
    IsLocalization.Away (parameterMap K Q) S := by
  have : IsLocalization.Away (algebraMap (Axes K) (Coordinate p q d Q) (parameterMap K Q)) S :=
    ‹IsLocalization.Away (axis p q d Q Q) S›
  exact localization_of_clear (A := Coordinate p q d Q) (parameterMap K Q)
    (inclusion_injective p q d hQ) clear

end KorasRussell.PolynomialCover
