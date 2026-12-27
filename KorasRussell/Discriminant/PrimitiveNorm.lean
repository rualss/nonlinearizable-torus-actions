module

public import KorasRussell.Discriminant.PellDescent

/-!
# Primality of a primitive quadratic norm

Relative primality of a vertical element and its conjugate, together
with the degree descent, forces the element to be prime. Its norm then
defines a prime in the coefficient ring.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

section Cancel

variable {R : Type*} [CommRing R] [IsDomain R] [DecompositionMonoid R]

private theorem dvd_of_balance {U W V Y : R} {r s : ℕ} (hrs : r < s)
    (hv : V ≠ 0) (hcop : IsRelPrime V Y)
    (he : U * V ^ r * Y ^ s = W * Y ^ r * V ^ s) : V ∣ U := by
  apply hcop.pow_right.dvd_of_dvd_mul_right (z := Y ^ s)
  apply (mul_dvd_mul_iff_right (pow_ne_zero r hv)).mp
  rw [← pow_succ', mul_right_comm U, he]
  exact dvd_mul_of_dvd_right (pow_dvd_pow V hrs) _

/-- Cancel the common conjugate powers in a balanced relation. -/
theorem dvd_or_dvd_of_balance {U W V Y : R} {r s : ℕ}
    (hv : V ≠ 0) (hy : Y ≠ 0) (hcop : IsRelPrime V Y)
    (hne : U ≠ W) (he : U * V ^ r * Y ^ s = W * Y ^ r * V ^ s) :
    V ∣ U ∨ V ∣ W := by
  rcases lt_trichotomy r s with h | rfl | h
  · exact Or.inl (dvd_of_balance h hv hcop he)
  · rw [mul_right_comm W] at he
    exact (hne (mul_right_cancel₀ (pow_ne_zero r hv)
      (mul_right_cancel₀ (pow_ne_zero r hy) he))).elim
  · rw [mul_right_comm U, mul_right_comm W] at he
    exact Or.inr (dvd_of_balance h hv hcop he.symm)

omit [IsDomain R] [DecompositionMonoid R] in
private theorem irreducible_of_dvd {V U : R} (hv : ¬IsUnit V) (hu : Irreducible U) (hd : V ∣ U) :
    Irreducible V := by
  obtain ⟨b, hb⟩ := hd
  have hb' := (hu.isUnit_or_isUnit hb).resolve_left hv
  exact (associated_mul_unit_left V b hb').irreducible (hb ▸ hu)

end Cancel

variable {T : Type*} [CommRing T] [IsDomain T] [CharZero T] {P : T[X]}
    [IsDomain (Double P)] [UniqueFactorizationMonoid (Double P)]

omit [IsDomain T] [CharZero T] [UniqueFactorizationMonoid (Double P)] in
theorem norm_ne_zero {V : Double P} (hv : V ≠ 0) : V.norm ≠ 0 := by
  intro h
  have := QuadraticAlgebra.algebraMap_norm_eq_mul_star V
  rw [h, map_zero] at this
  exact mul_ne_zero hv (star_ne_zero.mpr hv) this.symm

/-- A nonunit of constant norm with minimal nonzero quadratic coefficient,
coprime to its conjugate, is prime. -/
theorem prime_of_minimal (V : Double P) (hv : 0 < V.re.natDegree)
    (hnu : ¬IsUnit V) (hv' : V.norm.natDegree = 0)
    (hmin : ∀ Z : Double P, Z.im ≠ 0 → Z.norm.natDegree = 0 → V.im.natDegree ≤ Z.im.natDegree)
    (hcop : IsRelPrime V (star V)) : Prime V := by
  have hv0 : V ≠ 0 := fun h ↦ (ne_zero_of_natDegree_gt hv) (h ▸ rfl)
  obtain ⟨U, hU, hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hnu hv0
  have hne : U ≠ star U := by
    intro he
    have hu : U ∣ star V := by
      conv_lhs => rw [he]
      exact map_dvd QuadraticAlgebra.starAlgEquiv hdiv
    exact hU.not_isUnit (hcop hdiv hu)
  have hn : U.norm.natDegree = 0 :=
    Nat.eq_zero_of_le_zero ((natDegree_le_of_dvd (map_dvd QuadraticAlgebra.norm hdiv)
      (norm_ne_zero hv0)).trans_eq hv')
  obtain ⟨r, s, h⟩ := balance V hv hv' hmin U hn
  apply Irreducible.prime
  rcases dvd_or_dvd_of_balance hv0 (star_ne_zero.mpr hv0) hcop hne h with hu | hu
  · exact irreducible_of_dvd hnu hU hu
  · exact irreducible_of_dvd hnu ((MulEquiv.irreducible_iff
      (QuadraticAlgebra.starAlgEquiv (a := P) (b := 0))).mpr hU) hu

omit [IsDomain T] [CharZero T] in
theorem prime_of_norm (V : Double P) (a : T) (hn : V.norm = C a)
    (hv : Prime V) (hcop : IsRelPrime V (star V)) : Prime a := by
  let f := (algebraMap T[X] (Double P)).comp (C : T →+* T[X])
  have he : f a = V * star V := by
    rw [RingHom.comp_apply, ← hn, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hdiv : ∀ x : T, V ∣ f x → a ∣ x := by
    intro x h
    have hs : star V ∣ f x := by
      have hh := map_dvd QuadraticAlgebra.starAlgEquiv h
      rw [QuadraticAlgebra.starAlgEquiv_apply, show f x = algebraMap T[X] (Double P) (C x) from rfl,
        AlgEquiv.commutes] at hh
      exact hh
    have hu := hcop.mul_dvd h hs
    rw [← he] at hu
    have hd : C a ∣ C x := QuadraticAlgebra.algebraMap_dvd_iff_dvd.mp hu
    simpa using map_dvd (evalRingHom 0) hd
  have ha : a ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact mul_ne_zero hv.ne_zero (star_ne_zero.mpr hv.ne_zero) he.symm
  have hd : V ∣ f a := ⟨_, he⟩
  refine ⟨ha, fun hu ↦ hv.not_isUnit (isUnit_of_dvd_unit hd (hu.map f)), fun x y h ↦ ?_⟩
  have hh := hd.trans (map_dvd f h)
  rw [map_mul] at hh
  exact (hv.dvd_or_dvd hh).imp (hdiv x) (hdiv y)

end KorasRussell.Discriminant
