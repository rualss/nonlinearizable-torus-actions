module

public import KorasRussell.CyclicCovers.Splitting.Generation
public import KorasRussell.CyclicCovers.Splitting.Clearing

/-! # Generation of the generic unit group by excess vertical components -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

section Factorization

variable {T A B L J : Type*} [CommRing T] [CommRing A] [CommRing B]
    [CommRing L] [Algebra L B] [Fintype J] [IsDomain A] [UniqueFactorizationMonoid A]
    [UniqueFactorizationMonoid T] {ρ : T →+* A} {v : J → Bˣ}

omit [IsDomain A] [UniqueFactorizationMonoid A] in
theorem prime_below {p : A} (hp : Prime p) {c : T} (hc : c ≠ 0) (hd : p ∣ ρ c) :
    ∃ f : T, Prime f ∧ p ∣ ρ f := by
  induction c using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hc rfl).elim
  | h₂ u hu => exact (hp.not_isUnit (isUnit_of_dvd_unit hd (hu.map ρ))).elim
  | h₃ a q ha hq ih =>
    rw [map_mul] at hd
    rcases hp.dvd_or_dvd hd with h | h
    · exact ⟨q,hq,h⟩
    · exact ih ha h

omit [IsDomain A] in
theorem scalar_divisor_represented (hi : Function.Injective ρ) (η : A →+* B)
    (hu : ∀ a : A, IsUnit a → Represented L v (η a))
    (hpr : ∀ f : T, Prime f → ∀ p : A, Prime p → p ∣ ρ f → Represented L v (η p))
    {c : T} (hc : c ≠ 0) {U : A} (hd : U ∣ ρ c) :
    Represented L v (η U) := by
  induction U using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact ((map_ne_zero_iff ρ hi).mpr hc (zero_dvd_iff.mp hd)).elim
  | h₂ u h => exact hu _ h
  | h₃ a p _ hp ih =>
    obtain ⟨f, hf, he⟩ := prime_below hp hc ((dvd_mul_right _ _).trans hd)
    rw [map_mul]
    exact (hpr f hf p hp he).mul (ih ((dvd_mul_left _ _).trans hd))

end Factorization

section Cover

variable {K T J : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    {p q d k : ℕ} (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (e : Base K p q d k ≃ₐ[K] T[X]) {g : T[X]} {Q : K[X]}
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)

omit [IsAlgClosed K] [CharZero K] in
theorem generic_scalar [IsDomain T] [Fintype J] (v : J → (GenericCover Q g)ˣ)
    {c : T} (hc : c ≠ 0) :
    Represented (FractionRing T) v (genericMap Q g (algebraMap T (Pullback Q g) c)) := by
  rw [genericMap_scalar]
  exact represented_scalar _ _ (isUnit_iff_ne_zero.mpr
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc))

include hp hc hd he hg hQ in
theorem generic_generation {ι : Type*} (f : ι → T) (hpr : ∀ i, Prime (f i))
    (hcomplete : ∀ c : T, Prime c → 1 < fibreCount Q g c → ∃ i, Associated c (f i))
    {β : ι → Type*} [∀ i, Fintype (β i)]
    (D : ∀ i, Vertical (algebraMap T (Pullback Q g)) (f i) (β i))
    (b : ∀ i, β i) [Fintype (Excess β b)]
    (v : Excess β b → (GenericCover Q g)ˣ)
    (hv : ∀ j, genericMap Q g (component D b j) = v j)
    (x : (GenericCover Q g)ˣ) : Represented (FractionRing T) v x.val := by
  obtain ⟨hdom, hfac, _⟩ := coefficient_properties p q d k hp hc hd e
  obtain ⟨hdom', hfac', hunit, _⟩ :=
    pullback_of_equiv p q d k e he Q hp hc hd (ne_zero_of_natDegree_gt hQ)
  let ρ := algebraMap T (Pullback Q g)
  let η := genericMap Q g
  let L := FractionRing T
  have hi : Function.Injective ρ := scalarMap_injective Q g hQ
  have hu (a : Pullback Q g) (ha : IsUnit a) : Represented L v (η a) := by
    obtain ⟨c, hc, rfl⟩ := (hunit a).mp ha
    rw [IsScalarTower.algebraMap_apply K T (Pullback Q g)]
    exact generic_scalar v ((map_ne_zero_iff _ (algebraMap K T).injective).mpr hc)
  obtain ⟨a, c, U, ha, hc', hdiv, heq⟩ := generic_unit_lift Q g hQ x
  apply Represented.cancel (y := η (ρ a)) _ (generic_scalar v ha)
  change Represented L v (x.val * genericMap Q g (algebraMap T (Pullback Q g) a))
  rw [heq]
  apply scalar_divisor_represented hi η hu _ hc' hdiv
  intro r hr P hP h
  by_cases hs : 1 < fibreCount Q g r
  · obtain ⟨i, hii⟩ := hcomplete r hr hs
    have hh := h.trans (hii.map ρ).dvd
    have hn := (map_ne_zero_iff ρ hi).mpr (hpr i).ne_zero
    obtain ⟨j, hj⟩ := (D i).associated_of_dvd hn hP hh
    apply represented_associated η hu hj
    have hgen : ∀ a, a ≠ b i → Represented L v (η ((D i).elem a)) := by
      intro a hne
      let u : Excess β b := ⟨i, a, hne⟩
      change Represented L v (genericMap Q g (component D b u))
      rw [hv]
      exact represented_generator _ _ _
    by_cases hj' : j = b i
    · rw [hj']
      exact (D i).reference_represented η hu (generic_scalar v (hpr i).ne_zero) _ hgen
    exact hgen _ hj'
  · obtain ⟨D'⟩ := vertical_factors p q d k hp hc hd e g Q he hg hQ r hr
    have hpos := (component_count_pos g Q hQ hr).2
    have hc1 : fibreCount Q g r = 1 := by omega
    obtain ⟨hsub,hne⟩ := Nat.card_eq_one_iff_unique.mp hc1
    exact D'.singleton_represented η hu (generic_scalar v hr.ne_zero)
      ((map_ne_zero_iff ρ hi).mpr hr.ne_zero) hP h

end Cover
end KorasRussell.PolynomialCover.Splitting
