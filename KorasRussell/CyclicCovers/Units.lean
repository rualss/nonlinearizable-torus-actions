module

public import KorasRussell.CyclicCovers.Nagata
public import KorasRussell.CyclicCovers.Localization

/-!
# Units on polynomial base changes

A unit and its inverse become polynomials after clearing powers of the
parameter polynomial. Their product in the coefficient ring is a polynomial
in the parameter alone. The linear fibres then account for every possible
denominator, one factor at a time.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

/-- A rational function in one parameter that is a unit in the extension
must be constant if every irreducible parameter stays a nonunit. -/
theorem unit_of_fraction {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    (f : K[X] →+* A) (hf : Function.Injective f)
    (h : ∀ i, Irreducible i → ¬ IsUnit (f i)) {a : A} (ha : IsUnit a)
    (P Q : K[X]) (hQ : Q ≠ 0) (he : a * f Q = f P) :
    ∃ c : K, c ≠ 0 ∧ f (C c) = a := by
  induction Q using WfDvdMonoid.induction_on_irreducible generalizing P with
  | zero => exact (hQ rfl).elim
  | unit u hu =>
    have hfu : IsUnit (f P) := he ▸ ha.mul (hu.map f)
    have hP : IsUnit P := by
      by_contra hn
      obtain ⟨i, hi, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hn
        ((map_ne_zero_iff _ hf).mp hfu.ne_zero)
      exact h i hi (isUnit_of_dvd_unit (map_dvd f hdiv) hfu)
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.mp hP
    obtain ⟨d, hd, rfl⟩ := Polynomial.isUnit_iff.mp hu
    refine ⟨c / d, div_ne_zero hc.ne_zero hd.ne_zero, ?_⟩
    apply mul_right_cancel₀ (hd.map C |>.map f).ne_zero
    rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hd.ne_zero, he]
  | mul u i hu hi ih =>
    rw [map_mul, mul_left_comm] at he
    have hdiv : i ∣ P := by
      by_contra hn
      have hcop := (hi.coprime_iff_not_dvd.mpr hn).map f
      exact h i hi (hcop.isUnit_of_dvd ⟨_, he.symm⟩)
    obtain ⟨v, rfl⟩ := hdiv
    rw [map_mul f i v] at he
    exact ih v hu (mul_left_cancel₀ ((map_ne_zero_iff _ hf).mpr hi.ne_zero) he)

variable {K : Type*} [Field K] {p q d : ℕ} {Q : K[X]}

/-- The product of two cleared representatives of mutually inverse
functions is a power of `Q`. -/
theorem cleared_product (hQ : Q ≠ 0) (a b : Coordinate p q d Q) (hab : a * b = 1)
    (m n : ℕ) (u v : Axes K)
    (hu : a * axis p q d Q Q ^ m = algebraMap (Axes K) (Coordinate p q d Q) u)
    (hv : b * axis p q d Q Q ^ n = algebraMap (Axes K) (Coordinate p q d Q) v) :
    u * v = MvPolynomial.C (Q ^ (m + n)) := by
  apply inclusion_injective p q d hQ
  rw [map_mul, ← hu, ← hv, mul_mul_mul_comm, hab, one_mul, ← pow_add]
  exact (map_pow (axis p q d Q) Q (m + n)).symm

/-- Every global unit is a nonzero scalar. In particular this holds when
the parameter polynomial has repeated roots. -/
theorem scalar_units [IsAlgClosed K] (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (hQ : Q ≠ 0) (a : Coordinate p q d Q) :
    IsUnit a ↔ ∃ c : K, c ≠ 0 ∧ algebraMap K (Coordinate p q d Q) c = a := by
  have := domain q d hp hQ
  constructor
  · intro ha
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp ha
    obtain ⟨m, u, hu⟩ := clear a
    obtain ⟨n, v, hv⟩ := clear b
    have he := cleared_product hQ a b hb m n u v hu hv
    obtain ⟨P, _, rfl⟩ := (MvPolynomial.dvd_C_iff_exists (pow_ne_zero _ hQ)).mp
      (show u ∣ MvPolynomial.C (Q ^ (m + n)) from ⟨v, he.symm⟩)
    have hpr := prime_map_irreducible (axis p q d Q) (fun α ↦ fibre_prime α hp hc hd hQ)
    exact unit_of_fraction (axis p q d Q) (axis_injective p q d hQ)
      (fun i hi ↦ (hpr i hi).not_isUnit) ha P (Q ^ m) (pow_ne_zero m hQ)
      (by rw [map_pow]; exact hu)
  · rintro ⟨c, hc, rfl⟩
    exact (isUnit_iff_ne_zero.mpr hc).map _

end KorasRussell.PolynomialCover
