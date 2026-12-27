module

public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Coprime monomial curves

If a monic polynomial of degree `r` divides `Z^p - a`, taking the norm of
the class of `Z` in the quotient shows that `a^r` is a `p`-th power.
For `a = -t^q`, taking degrees after clearing denominators gives `p ∣ qr`.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

/-- A norm criterion which also handles composite exponents. -/
theorem binomial_irreducible {L : Type*} [Field L] {p : ℕ} (hp : 0 < p) (a : L)
    (h : ∀ (r : ℕ) (b : L), b ^ p = a ^ r → p ∣ r) :
    Irreducible (X ^ p - C a) := by
  have hn : ¬ IsUnit (X ^ p - C a) := by
    rw [Polynomial.isUnit_iff_degree_eq_zero, degree_X_pow_sub_C hp, Nat.cast_eq_zero]
    exact hp.ne'
  rw [irreducible_iff_lt_natDegree_lt (X_pow_sub_C_ne_zero hp a) hn]
  intro f hf hr hd
  rw [natDegree_X_pow_sub_C, Finset.mem_Ioc] at hr
  have he : AdjoinRoot.root f ^ p = AdjoinRoot.of f a := by
    have hz := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ hd (AdjoinRoot.eval₂_root f)
    simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] using hz
  have hdvd : p ∣ f.natDegree := by
    apply h _ (Algebra.norm L (AdjoinRoot.root f))
    rw [← map_pow, he, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap,
      (AdjoinRoot.powerBasis hf.ne_zero).finrank, AdjoinRoot.powerBasis_dim hf.ne_zero]
  have := Nat.le_of_dvd hr.1 hdvd
  omega

/-- A binomial over `K(t)` with relatively prime exponents is irreducible. -/
theorem cusp_irreducible_field (K : Type*) [Field K] {p q : ℕ} (hp : 0 < p)
    (hc : Nat.Coprime p q) :
    Irreducible (X ^ p - C (algebraMap K[X] (FractionRing K[X]) (-(X ^ q)))) := by
  apply binomial_irreducible hp
  intro r b hb
  obtain ⟨c, d, hd, rfl⟩ := IsFractionRing.div_surjective K[X] b
  have hd0 : d ≠ 0 := nonZeroDivisors.coe_ne_zero (⟨d,hd⟩ : nonZeroDivisors K[X])
  have hi := IsFractionRing.injective K[X] (FractionRing K[X])
  have he : c ^ p = (-(X ^ q)) ^ r * d ^ p := by
    apply hi
    rw [map_mul, map_pow, map_pow, map_pow]
    rw [div_pow] at hb
    exact (div_eq_iff (pow_ne_zero _ (show algebraMap K[X] (FractionRing K[X]) d ≠ 0 from
      fun hz ↦ hd0 (hi (hz.trans (map_zero _).symm))))).mp hb
  have hdg := congrArg natDegree he
  rw [natDegree_mul (pow_ne_zero _ (neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero)))
      (pow_ne_zero _ hd0), natDegree_pow, natDegree_pow, natDegree_pow, natDegree_neg,
      natDegree_X_pow] at hdg
  apply hc.dvd_of_dvd_mul_left
  rw [Nat.mul_comm q r]
  apply (Nat.dvd_add_iff_left (dvd_mul_right p d.natDegree)).mpr
  rw [← hdg]
  exact dvd_mul_right _ _

/-- The coprime cusp equation is prime over every field. -/
theorem cusp_prime (K : Type*) [Field K] {p q : ℕ} (hp : 0 < p) (hc : Nat.Coprime p q) :
    Prime (X ^ p + C (X ^ q : K[X])) := by
  apply Irreducible.prime
  rw [← sub_neg_eq_add, ← map_neg]
  apply Polynomial.Monic.irreducible_of_irreducible_map
    (algebraMap K[X] (FractionRing K[X])) _ (monic_X_pow_sub_C _ hp.ne')
  simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] using
    cusp_irreducible_field K hp hc

end KorasRussell.PolynomialCover
