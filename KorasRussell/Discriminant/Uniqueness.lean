module

public import KorasRussell.Discriminant.Balance
public import KorasRussell.Discriminant.Minimal

/-! # Uniqueness of the split divisor for an arbitrary double cover -/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] [IsDomain T] [CharZero T] {P : T[X]}
    [IsDomain (Double P)] [UniqueFactorizationMonoid (Double P)]

/-- For nonconstant `P`, if the double cover is factorial with no units
depending on `u`, two split prime divisors must be associates. -/
theorem squareMod_unique (hp : 0 < P.natDegree)
    (hunit : ∀ a : Double P, IsUnit a → a.im = 0)
    {f r : T} (hf : Prime f) (hr : Prime r)
    (hs : SquareMod P f) (hs' : SquareMod P r) : Associated f r := by
  obtain ⟨U, hU⟩ := (squareMod_iff_norm hf).mp hs
  obtain ⟨W, hW⟩ := (squareMod_iff_norm hr).mp hs'
  have hu := hU.prime (prime_C_iff.mpr hf)
  have hw := hW.prime (prime_C_iff.mpr hr)
  have hu' := (irreducible_of_prime_norm hu).prime
  have hw' := (irreducible_of_prime_norm hw).ne_zero
  have hn := norm_constant hf hU
  have hn' := norm_constant hr hW
  obtain ⟨V, hv, hv', hmin⟩ := exists_minimal (im_ne_zero_of_prime_norm hu) hn
  have hv0 : V ≠ 0 := fun h ↦ hv (h ▸ rfl)
  have hpos := norm_re_pos hp hv hv'
  have hd := dvd_of_two_balances hu' (star_ne_zero.mpr hu'.ne_zero)
    hw' (star_ne_zero.mpr hw') hv0 (star_ne_zero.mpr hv0)
    (not_dvd_star_of_prime_norm hp hu hn hunit) (ne_star (im_ne_zero_of_prime_norm hw))
    (balance V hpos hv' hmin U hn) (balance V hpos hv' hmin W hn')
  have hnw : U.norm ∣ W.norm := by
    rcases hd with h | h
    · exact _root_.map_dvd QuadraticAlgebra.norm h
    · simpa only [QuadraticAlgebra.norm_star] using _root_.map_dvd QuadraticAlgebra.norm h
  have hfr := hU.dvd.trans (hnw.trans hW.symm.dvd)
  exact hf.associated_of_dvd hr (by simpa using _root_.map_dvd (evalRingHom 0) hfr)

end KorasRussell.Discriminant
