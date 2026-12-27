module

public import KorasRussell.CyclicCovers.Splitting.Coordinates
public import KorasRussell.CyclicCovers.Splitting.Orders

/-! # The omitted component and generation by vertical primes -/

@[expose] public section

noncomputable section

namespace KorasRussell.PolynomialCover.Splitting

variable {T A B L ι J : Type*} [CommRing T] [CommRing A] [CommRing B]
    [CommRing L] [Algebra L B] [Fintype J] {ρ : T →+* A} {f : T}

theorem represented_associated {v : J → Bˣ} (η : A →+* B)
    (hu : ∀ a : A, IsUnit a → Represented L v (η a))
    {x y : A} (h : Associated x y) (hx : Represented L v (η x)) :
    Represented L v (η y) := by
  obtain ⟨u, rfl⟩ := h
  rw [map_mul]
  exact hx.mul (hu _ u.isUnit)

theorem Vertical.product_associated [IsDomain A] [UniqueFactorizationMonoid A]
    [Fintype ι] (D : Vertical ρ f ι) :
    Associated (ρ f) (∏ i, D.elem i) := by
  apply associated_of_dvd_dvd
  · rw [D.detect]
    exact fun i ↦ Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  · apply Fintype.prod_dvd_of_isRelPrime
    · exact fun i j h ↦ (D.prime i).irreducible.isRelPrime_iff_not_dvd.mpr (D.distinct i j h)
    · exact fun i ↦ (D.contraction i f).mpr dvd_rfl

theorem Vertical.associated_of_dvd [IsDomain A] (D : Vertical ρ f ι)
    (hne : ρ f ≠ 0) {U : A} (hp : Prime U) (hd : U ∣ ρ f) :
    ∃ i, Associated (D.elem i) U := by
  by_contra! h
  obtain ⟨z, hz⟩ := hd
  have hd' : ρ f ∣ z := by
    rw [D.detect]
    intro i
    have hu := (D.contraction i f).mpr dvd_rfl
    rw [hz] at hu
    exact ((D.prime i).dvd_or_dvd hu).resolve_left (fun h' ↦
      h i ((D.prime i).associated_of_dvd hp h'))
  apply hp.not_isUnit
  apply isUnit_of_dvd_one
  apply (mul_dvd_mul_iff_right (right_ne_zero_of_mul (hz ▸ hne) : z ≠ 0)).mp
  rwa [one_mul, ← hz]

variable [IsDomain A] [UniqueFactorizationMonoid A] {v : J → Bˣ}

/-- Omit one component from a fibre. Its class is the inverse of the
product of the remaining components, modulo scalar units. -/
theorem Vertical.reference_represented [Fintype ι] (D : Vertical ρ f ι)
    (η : A →+* B) (hu : ∀ a : A, IsUnit a → Represented L v (η a))
    (hf : Represented L v (η (ρ f))) (b : ι)
    (h : ∀ i, i ≠ b → Represented L v (η (D.elem i))) :
    Represented L v (η (D.elem b)) := by
  classical
  have hprod := represented_associated η hu D.product_associated hf
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b), map_mul, map_prod] at hprod
  apply hprod.cancel
  exact Finset.prod_induction _ (Represented L v) (fun _ _ ↦ Represented.mul)
    (represented_one L v) (fun i hi ↦ h i (Finset.mem_erase.mp hi).1)

omit [UniqueFactorizationMonoid A] in
theorem Vertical.singleton_represented [Subsingleton ι] [Nonempty ι]
    (D : Vertical ρ f ι) (η : A →+* B) (hu : ∀ a : A, IsUnit a → Represented L v (η a))
    (hf : Represented L v (η (ρ f))) (hne : ρ f ≠ 0)
    {U : A} (hp : Prime U) (hd : U ∣ ρ f) : Represented L v (η U) := by
  obtain ⟨i, hi⟩ := D.associated_of_dvd hne hp hd
  have h : Associated (ρ f) (D.elem i) := by
    refine associated_of_dvd_dvd ((D.detect _).mpr ?_) ((D.contraction i _).mpr dvd_rfl)
    exact fun j ↦ by rw [Subsingleton.elim j i]
  exact represented_associated η hu (h.trans hi) hf

end KorasRussell.PolynomialCover.Splitting
