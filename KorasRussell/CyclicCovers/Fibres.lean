module

public import KorasRussell.CyclicCovers.Cusp
public import KorasRussell.CyclicCovers.Presentation
public import KorasRussell.CyclicCovers.Specialization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Integral total space and prime vertical divisors

The defining equation is linear and primitive in `y`. At a root of `Q`
its specialization is the coprime cusp equation with a free variable.
At any other parameter the leading coefficient is a unit.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K : Type*} [Field K] {p q d : ℕ} {Q : K[X]}

theorem cusp_prime_mv (K : Type*) [Field K] (hp : 0 < p) (hc : Nat.Coprime p q) :
    Prime (MvPolynomial.X 0 ^ p + MvPolynomial.X 1 ^ q : MvPolynomial (Fin 2) K) := by
  apply (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv K 1)).mp
  rw [map_add, map_pow, map_pow, MvPolynomial.finSuccEquiv_X_zero,
    show (1 : Fin 2) = (0 : Fin 1).succ from rfl, MvPolynomial.finSuccEquiv_X_succ]
  apply (MulEquiv.prime_iff
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)).mp
  have he : (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
      (MvPolynomial.X 0) = X := by
    change MvPolynomial.uniqueAlgEquiv K (Fin 1) (MvPolynomial.X 0) = X
    rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]
  rw [mapEquiv_apply, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_pow, map_C]
  change Prime (X ^ p + C ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.X 0)) ^ q)
  rw [he, ← map_pow]
  exact cusp_prime K hp hc

theorem parameterMap_injective (K : Type*) [Field K] : Function.Injective (parameterMap K) :=
  MvPolynomial.C_injective _ _

theorem degree_equation (p q d : ℕ) (hQ : Q ≠ 0) : (equation p q d Q).degree = 1 :=
  degree_linear (pow_ne_zero _ ((map_ne_zero_iff _ (parameterMap_injective K)).mpr hQ))

theorem inclusion_injective (p q d : ℕ) (hQ : Q ≠ 0) :
    Function.Injective (algebraMap (Axes K) (Coordinate p q d Q)) :=
  AdjoinRoot.of.injective_of_degree_ne_zero (by rw [degree_equation p q d hQ]; exact one_ne_zero)

theorem axis_injective (p q d : ℕ) (hQ : Q ≠ 0) :
    Function.Injective (axis p q d Q) :=
  (inclusion_injective p q d hQ).comp (parameterMap_injective K)

theorem equation_prime (q d : ℕ) (hp : 0 < p) (hQ : Q ≠ 0) : Prime (equation p q d Q) := by
  apply Irreducible.prime
  apply irreducible_C_mul_X_add_C
    (pow_ne_zero _ ((map_ne_zero_iff _ (parameterMap_injective K)).mpr hQ))
  apply IsRelPrime.pow_left
  intro f hf hg
  obtain ⟨b, _, rfl⟩ := (MvPolynomial.dvd_C_iff_exists hQ).mp hf
  have hh := (MvPolynomial.C_dvd_iff_dvd_coeff b _).mp hg (Finsupp.single 0 p)
  have hne : Finsupp.single (0 : Fin 2) p ≠ Finsupp.single 1 q := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [hp.ne'] at this
  have hunit : b ∣ 1 := by
    simpa [parameterMap, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_C, hne, hp.ne'] using hh
  exact (isUnit_of_dvd_one hunit).map MvPolynomial.C

theorem domain (q d : ℕ) (hp : 0 < p) (hQ : Q ≠ 0) : IsDomain (Coordinate p q d Q) :=
  AdjoinRoot.isDomain_of_prime (equation_prime q d hp hQ)

theorem specialized_equation_prime (Q : K[X]) (α : K) (hp : 0 < p)
    (hc : Nat.Coprime p q) (hd : 0 < d) :
    Prime ((equation p q d Q).map (MvPolynomial.map (evalRingHom α))) := by
  rw [equation, parameterMap, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, map_C,
    map_pow (MvPolynomial.map (evalRingHom α)), map_add (MvPolynomial.map (evalRingHom α)),
    map_add (MvPolynomial.map (evalRingHom α)), map_pow (MvPolynomial.map (evalRingHom α)),
    map_pow (MvPolynomial.map (evalRingHom α)), MvPolynomial.map_X, MvPolynomial.map_X,
    MvPolynomial.map_C, coe_evalRingHom]
  by_cases h : eval α Q = 0
  · rw [h, map_zero, zero_pow hd.ne', map_zero, zero_mul, zero_add, add_zero, prime_C_iff]
    exact cusp_prime_mv K hp hc
  · have hu : IsUnit ((MvPolynomial.C (eval α Q) : MvPolynomial (Fin 2) K) ^ d) :=
      ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C).pow _
    exact (irreducible_C_mul_X_add_C hu.ne_zero
      (fun a ha _ ↦ isUnit_of_dvd_unit ha hu)).prime

/-- Each vertical divisor is prime, with no restriction on the multiplicity
of `α` in `Q`. -/
theorem fibre_prime (α : K) (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (hQ : Q ≠ 0) : Prime (axis p q d Q (X - C α)) := by
  have hf : Function.Surjective (evalRingHom α) := fun c ↦ ⟨C c, eval_C⟩
  have hk : ∀ a, evalRingHom α a = 0 ↔ X - C α ∣ a := fun a ↦ dvd_iff_isRoot.symm
  have hn := (map_ne_zero_iff _ (axis_injective p q d hQ)).mpr (X_sub_C_ne_zero α)
  exact prime_of_specialization (MvPolynomial.map (evalRingHom α))
    (MvPolynomial.map_surjective _ hf) (parameterMap K (X - C α))
    (fun f ↦ (MvPolynomial.C_dvd_iff_map_hom_eq_zero _ _ hk f).symm)
    (equation p q d Q) hn (specialized_equation_prime Q α hp hc hd)

end KorasRussell.PolynomialCover
