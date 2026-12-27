module

public import KorasRussell.Discriminant.GenericMap

/-!
# A single integral generator of the generic quadratic unit group

A prime norm identifies one distinguished prime element and its
conjugate. Every scalar prime other than the split prime stays prime,
so clearing a generic unit and its inverse leaves only powers of the
distinguished generator modulo scalar units.
-/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] [IsDomain T] {P : T[X]}

omit [IsDomain T] in
theorem scalar_injective (P : T[X]) : Function.Injective (algebraMap T (Double P)) :=
  QuadraticAlgebra.algebraMap_injective.comp C_injective

theorem scalar_represented (P : T[X]) (v : Unit → (GenericDouble P)ˣ) {c : T} (hc : c ≠ 0) :
    Represented (FractionRing T) v (genericInclusion P (algebraMap T (Double P) c)) := by
  rw [genericInclusion_scalar]
  exact represented_scalar _ _ (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc))

variable [UniqueFactorizationMonoid T] [CharZero T] [IsDomain (Double P)]
    [UniqueFactorizationMonoid (Double P)] {d : T} {U : Double P}

/-- Every generic unit is a power of the chosen unit times a scalar. -/
theorem generated_by_prime_norm (hP : 0 < P.natDegree) (hd : Prime d)
    (hu : U.norm = C d)
    (hunit : ∀ a : Double P, IsUnit a → ∃ t : T, t ≠ 0 ∧ algebraMap T (Double P) t = a)
    (V : (GenericDouble P)ˣ) (hv : V.val = genericInclusion P U) (W : (GenericDouble P)ˣ) :
    ∃ (b : (FractionRing T)ˣ) (n : ℤ), W = scalarUnit P b * V ^ n := by
  let L := FractionRing T
  let η := genericInclusion P
  let ρ := algebraMap T (Double P)
  let v : Unit → (GenericDouble P)ˣ := fun _ ↦ V
  have hunit' (a : Double P) (h : IsUnit a) : a.im = 0 := by
    obtain ⟨t, _, rfl⟩ := hunit a h
    rfl
  have hunit'' (a : Double P) (h : IsUnit a) : Represented L v (η a) := by
    obtain ⟨t, ht, rfl⟩ := hunit a h
    exact scalar_represented P v ht
  have hpr : Prime U := (irreducible_of_prime_norm
    (hu.symm ▸ (prime_C_iff.mpr hd))).prime
  have hpr' : Prime (star U) := (MulEquiv.prime_iff
    (QuadraticAlgebra.starAlgEquiv (a := P) (b := 0))).mpr hpr
  have he : ρ d = U * star U := by
    change algebraMap T[X] (Double P) (C d) = _
    rw [← hu, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  have hs : SquareMod P d := (squareMod_iff_norm hd).mpr ⟨U, Associated.of_eq hu.symm⟩
  have hgen : Represented L v (η U) := by
    change Represented L v (genericInclusion P U)
    rw [← hv]
    exact represented_generator L v ()
  have hstar : Represented L v (η (star U)) := by
    apply Represented.cancel (y := η U) _ hgen
    rw [mul_comm, ← _root_.map_mul, ← he]
    exact scalar_represented P v hd.ne_zero
  have hfactor (f : T) (hf : Prime f) (z : Double P) (hz : Prime z) (hdiv : z ∣ ρ f) :
      Represented L v (η z) := by
    by_cases h : SquareMod P f
    · have hfd := squareMod_unique hP hunit' hf hd h hs
      have hh := hdiv.trans (hfd.map ρ).dvd
      rw [he] at hh
      rcases hz.dvd_or_dvd hh with h' | h'
      · exact represented_associated η hunit'' (hz.associated_of_dvd hpr h').symm hgen
      · exact represented_associated η hunit'' (hz.associated_of_dvd hpr' h').symm hstar
    · have ha : Prime (ρ f) := by_contra fun hn ↦ h ((squareMod_iff_not_prime P hf).mpr hn)
      exact represented_associated η hunit'' (hz.associated_of_dvd ha hdiv).symm
        (scalar_represented P v hf.ne_zero)
  obtain ⟨a, c, Z, ha, hc, hdiv, hz⟩ := generic_divisor P W
  have hZ := scalar_divisor_represented (scalar_injective P) η hunit'' hfactor hc hdiv
  have hW : Represented L v W.val := by
    apply Represented.cancel (y := η (ρ a)) _ (scalar_represented P v ha)
    exact hz.symm ▸ hZ
  obtain ⟨⟨b,z⟩, hw⟩ := hW
  refine ⟨b, z.toAdd (), Units.ext ?_⟩
  change (scalarUnit P b * ∏ i : Unit, V ^ z.toAdd i).val = W.val at hw
  simpa using hw.symm

end KorasRussell.Discriminant
