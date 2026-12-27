module

public import KorasRussell.CyclicCovers.Splitting.Orders

/-!
# Multiplicative independence modulo the fraction field

An integer relation among units is cleared to an equality in the
original ring. Orders at a component and its reference component then
recover the coefficient of that component in the relation.
-/

@[expose] public section

noncomputable section

namespace KorasRussell.PolynomialCover.Splitting

variable {T A B L ι : Type*} [CommRing T] [CommRing A] [CommRing B]
    [Field L] [Algebra T L] [IsFractionRing T L] [Algebra L B]

section Clear

variable [Fintype ι]

theorem signed_product (v : ι → Bˣ) (z : ι → ℤ) :
    (∏ i, v i ^ (z i).toNat) =
      (∏ i, v i ^ z i) * (∏ i, v i ^ (-z i).toNat) := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
  congr 1
  omega

theorem product_lift (η : A →+* B) (u : ι → A) (v : ι → Bˣ) (hv : ∀ i, η (u i) = v i)
    (n : ι → ℕ) :
    η (∏ i, u i ^ n i) = (∏ i, v i ^ n i).val := by
  change _ = (Units.coeHom B) _
  rw [map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow, map_pow, hv]
  rfl

theorem clear_unit_relation [Nontrivial B] [Nontrivial T] (ρ : T →+* A)
    (η : A →+* B) (hi : Function.Injective η)
    (hη : ∀ a, η (ρ a) = algebraMap L B (algebraMap T L a))
    (u : ι → A) (v : ι → Bˣ) (hv : ∀ i, η (u i) = v i) (z : ι → ℤ)
    (zeta : L) (he : (∏ i, v i ^ z i).val = algebraMap L B zeta) :
    ∃ c d : T, c ≠ 0 ∧ d ≠ 0 ∧
      ρ c * ∏ i, u i ^ (z i).toNat = ρ d * ∏ i, u i ^ (-z i).toNat := by
  obtain ⟨d, c, hc, hcd⟩ := IsFractionRing.div_surjective T zeta
  have hc' : c ≠ 0 := nonZeroDivisors.coe_ne_zero ⟨c, hc⟩
  have hL := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (K := L) hc
  have hd : d ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_div] at hcd
    rw [← hcd, map_zero] at he
    exact Units.ne_zero _ he
  refine ⟨c, d, hc', hd, hi ?_⟩
  rw [map_mul, map_mul, hη, hη, product_lift η u v hv, product_lift η u v hv,
    signed_product, Units.val_mul, he, ← mul_assoc, ← map_mul, mul_comm _ zeta,
    ← (div_eq_iff hL).mp hcd]

end Clear

variable [IsDomain T] [UniqueFactorizationMonoid T] [IsDomain A] [UniqueFactorizationMonoid A]
    [Nontrivial B] {ρ : T →+* A} {f : ι → T} {β : ι → Type*}

theorem independent_components (D : ∀ i, Vertical ρ (f i) (β i))
    (b : ∀ i, β i) [Fintype (Excess β b)]
    (hp : ∀ i, Prime (f i)) (hf : ∀ i j, i ≠ j → ¬Associated (f i) (f j))
    (hρ : Function.Injective ρ) (hs : ∀ i, Squarefree (ρ (f i)))
    (η : A →+* B) (hi : Function.Injective η)
    (hη : ∀ a, η (ρ a) = algebraMap L B (algebraMap T L a))
    (v : Excess β b → Bˣ) (hv : ∀ i, η (component D b i) = v i) :
    IndependentUnits (L := L) v := by
  rintro z ⟨zeta, he⟩
  obtain ⟨c, d, hc, hd, heq⟩ := clear_unit_relation ρ η hi hη _ v hv z zeta he
  ext i
  have h1 := order_difference D b hp hf hρ hs c hc (fun j ↦ (z j).toNat) i
  have h2 := order_difference D b hp hf hρ hs d hd (fun j ↦ (-z j).toNat) i
  rw [heq] at h1
  change z i = 0
  omega

end KorasRussell.PolynomialCover.Splitting
