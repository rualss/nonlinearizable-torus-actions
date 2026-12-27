module

public import KorasRussell.Discriminant.NormFactor

/-! # Degree and leading coefficient restrictions for a split divisor -/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] [IsDomain T] {P : T[X]} {f : T}

theorem norm_degree (hp : 0 < P.natDegree) {U : Double P}
    (hu : U.im ≠ 0) (hn : U.norm.natDegree = 0) :
    2 * U.re.natDegree = P.natDegree + 2 * U.im.natDegree ∧
    U.re.leadingCoeff ^ 2 = P.leadingCoeff * U.im.leadingCoeff ^ 2 := by
  have he : U.re ^ 2 = U.norm + P * U.im ^ 2 := by rw [norm_formula, sub_add_cancel]
  have hdeg : (P * U.im ^ 2).natDegree = P.natDegree + 2 * U.im.natDegree := by
    rw [natDegree_mul (ne_zero_of_natDegree_gt hp) (pow_ne_zero _ hu), natDegree_pow]
  have hlt : U.norm.natDegree < (P * U.im ^ 2).natDegree := by omega
  constructor
  · rw [← natDegree_pow, he, natDegree_add_eq_right_of_natDegree_lt hlt, hdeg]
  · rw [← leadingCoeff_pow, he, leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),
      leadingCoeff_mul, leadingCoeff_pow]

theorem norm_re_pos (hp : 0 < P.natDegree) {U : Double P}
    (hu : U.im ≠ 0) (hn : U.norm.natDegree = 0) : 0 < U.re.natDegree := by
  have := (norm_degree hp hu hn).1
  omega

theorem norm_constant {U : Double P} (hf : Prime f) (hn : Associated (C f) U.norm) :
    U.norm.natDegree = 0 :=
  Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd hn.symm.dvd
    (C_ne_zero.mpr hf.ne_zero)).trans_eq (natDegree_C _))

theorem square_of_sq_mul [IsIntegrallyClosed T] {a b c : T} (hc : c ≠ 0)
    (he : b ^ 2 = a * c ^ 2) : IsSquare a := by
  apply square_of_fraction
  let ρ := algebraMap T (FractionRing T)
  have hc' : ρ c ≠ 0 := (map_ne_zero_iff ρ (IsFractionRing.injective _ _)).mpr hc
  rw [isSquare_iff_exists_sq]
  exact ⟨ρ b / ρ c, by
    rw [div_pow, eq_div_iff (pow_ne_zero _ hc'), ← map_pow, ← map_mul, ← he, map_pow]⟩

/-- An odd degree or a nonsquare leading coefficient rules out splitting. -/
theorem degree_of_squareMod [UniqueFactorizationMonoid T] [UniqueFactorizationMonoid (Double P)]
    (hp : 0 < P.natDegree) (hf : Prime f) (hs : SquareMod P f) :
    Even P.natDegree ∧ IsSquare P.leadingCoeff := by
  obtain ⟨U, hU⟩ := (squareMod_iff_norm hf).mp hs
  have hu := im_ne_zero_of_prime_norm (hU.prime (prime_C_iff.mpr hf))
  obtain ⟨hd, he⟩ := norm_degree hp hu (norm_constant hf hU)
  exact ⟨⟨U.re.natDegree - U.im.natDegree, by omega⟩,
    square_of_sq_mul (leadingCoeff_ne_zero.mpr hu) he⟩

end KorasRussell.Discriminant
