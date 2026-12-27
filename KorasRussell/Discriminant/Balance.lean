module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Tactic.LinearCombination

/-! # Comparing two balanced products by a single prime multiplicity -/

@[expose] public section

namespace KorasRussell.Discriminant

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

private theorem order_product {U V Y Z : R} (hU : Prime U) (hv : V ≠ 0) (hy : Y ≠ 0)
    (hz : Z ≠ 0) (r s : ℕ) :
    multiplicity U (Z * V ^ r * Y ^ s) =
      multiplicity U Z + r * multiplicity U V + s * multiplicity U Y := by
  have h := mul_ne_zero hz (pow_ne_zero r hv)
  rw [multiplicity_mul hU (.of_prime_left hU (mul_ne_zero h (pow_ne_zero s hy))),
    multiplicity_mul hU (.of_prime_left hU h), multiplicity_pow hU, multiplicity_pow hU]

/-- If two conjugate pairs satisfy balanced relations with the same
element, a prime distinguishing the first pair has to divide one of the
elements of the second pair. -/
theorem dvd_of_two_balances {U U' W W' V Y : R} (hU : Prime U) (hu' : U' ≠ 0)
    (hw : W ≠ 0) (hw' : W' ≠ 0) (hv : V ≠ 0) (hy : Y ≠ 0)
    (hnd : ¬U ∣ U') (hne : W ≠ W')
    (h1 : ∃ r s : ℕ, U * V ^ r * Y ^ s = U' * Y ^ r * V ^ s)
    (h2 : ∃ r s : ℕ, W * V ^ r * Y ^ s = W' * Y ^ r * V ^ s) :
    U ∣ W ∨ U ∣ W' := by
  obtain ⟨r, s, h⟩ := h1
  have hu := congrArg (multiplicity U) h
  rw [order_product hU hv hy hU.ne_zero, order_product hU hy hv hu',
    hU.irreducible.multiplicity_self, multiplicity_eq_zero_of_not_dvd hnd] at hu
  have hdiff : multiplicity U V ≠ multiplicity U Y := by
    intro he
    rw [he] at hu
    omega
  by_contra! hdiv
  obtain ⟨i, j, h⟩ := h2
  have hij : i ≠ j := by
    rintro rfl
    rw [mul_right_comm W'] at h
    exact hne (mul_right_cancel₀ (pow_ne_zero i hv) (mul_right_cancel₀ (pow_ne_zero i hy) h))
  have hwv := congrArg (multiplicity U) h
  rw [order_product hU hv hy hw, order_product hU hy hv hw',
    multiplicity_eq_zero_of_not_dvd hdiv.1, multiplicity_eq_zero_of_not_dvd hdiv.2,
    zero_add, zero_add] at hwv
  let a := multiplicity U V
  let b := multiplicity U Y
  have hi : (i : ℤ)*a + (j : ℤ)*b = (i : ℤ)*b + (j : ℤ)*a := by exact_mod_cast hwv
  have he : ((i : ℤ)-j) * ((a : ℤ)-b) = 0 := by linear_combination hi
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hij))
    (sub_ne_zero.mpr (by exact_mod_cast hdiff : (a : ℤ) ≠ b)) he

end KorasRussell.Discriminant
