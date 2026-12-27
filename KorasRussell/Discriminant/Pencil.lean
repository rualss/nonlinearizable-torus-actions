module

public import KorasRussell.CyclicCovers.Coefficients
public import KorasRussell.Discriminant.Primitive

/-! # The entire pencil of primitive discriminants -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T]

theorem greatest_of_relPrime [IsDomain T] [DecompositionMonoid T] {A c D A₀ c₀ : T}
    (ha : A ≠ 0) (hA : A = D * A₀) (hc : c = D * c₀) (hcop : IsRelPrime A₀ c₀) :
    ∀ r : T, r ∣ A → r ∣ c → r ∣ D := by
  intro r hr hr'
  rw [hA] at hr ha
  rw [hc] at hr'
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hr
  obtain ⟨w, rfl⟩ := hu
  have hu0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  rw [mul_assoc, mul_dvd_mul_iff_left hu0] at hr'
  exact mul_dvd_mul_left _ ((hcop.of_dvd_left hv).dvd_of_dvd_mul_right hr')

theorem relPrime_of_greatest [IsDomain T] {A c D A₀ c₀ : T}
    (ha : A ≠ 0) (hA : A = D * A₀) (hc : c = D * c₀)
    (hD : ∀ r : T, r ∣ A → r ∣ c → r ∣ D) : IsRelPrime A₀ c₀ := by
  intro r hr hr'
  have hD0 := left_ne_zero_of_mul (show D * A₀ ≠ 0 by rwa [← hA])
  have hd := hD (D * r) (hA ▸ mul_dvd_mul_left D hr) (hc ▸ mul_dvd_mul_left D hr')
  apply isUnit_of_dvd_one
  exact (mul_dvd_mul_iff_left hD0).mp (by rwa [mul_one])

variable {K : Type*} [Field K] [CharZero K] [Algebra K T]

theorem pencil_relPrime [IsDomain T] {A₀ c₀ : T} (hcop : IsRelPrime A₀ c₀) (b : T)
    (α β : K) (hne : α ≠ β)
    (hα : Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))) :
    IsRelPrime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))
      (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T β)) := by
  let f := c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α)
  apply hα.irreducible.isRelPrime_iff_not_dvd.mpr
  intro h
  have hu : IsUnit (algebraMap K T (4 * (α - β))) :=
    (isUnit_iff_ne_zero.mpr (mul_ne_zero (OfNat.ofNat_ne_zero _) (sub_ne_zero.mpr hne))).map _
  have hdiv : f ∣ A₀ ^ 2 := by
    apply hu.dvd_mul_left.mp
    have H := dvd_sub (dvd_refl f) h
    convert H using 1
    unfold f
    rw [map_mul, map_ofNat, map_sub]
    ring
  have hA := hα.dvd_of_dvd_pow hdiv
  have hc : f ∣ c₀ ^ 2 := by
    rw [show c₀ ^ 2 = f + 4 * A₀ ^ 2 * (b - algebraMap K T α) from (sub_add_cancel _ _).symm]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdiv _) _)
  exact hα.not_isUnit (hcop hA (hα.dvd_of_dvd_pow hc))

variable [IsAlgClosed K]

/-- Every choice of greatest common divisor gives the primality theorem. -/
theorem primitive_discriminant_of_gcd (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (A c b D A₀ c₀ : T)
    (ha : A ≠ 0) (he : e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b)
    (hA : A = D * A₀) (hc' : c = D * c₀) (hD : ∀ r : T, r ∣ A → r ∣ c → r ∣ D) (α : K) :
    Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α)) := by
  have := (coefficient_properties p q d k hp hc hd e).1
  exact primitive_discriminant p q d k hp hc hd e A c b D A₀ c₀ ha he hA hc'
    (relPrime_of_greatest ha hA hc' hD) α

/-- The normalized pair exists and its entire discriminant pencil
consists of pairwise relatively prime prime elements. -/
theorem discriminant_pencil {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (A c b : T) (ha : A ≠ 0)
    (he : e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b) :
    ∃ D A₀ c₀ : T, A = D * A₀ ∧ c = D * c₀ ∧
      (∀ r : T, r ∣ A → r ∣ c → r ∣ D) ∧ IsRelPrime A₀ c₀ ∧
      (∀ α : K, Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))) ∧
      ∀ α β : K, α ≠ β →
        IsRelPrime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α))
          (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T β)) := by
  obtain ⟨hdom, hfac, _⟩ := coefficient_properties p q d k hp hc hd e
  obtain ⟨A₀, c₀, D, hcop, hA, hc'⟩ := UniqueFactorizationMonoid.exists_reduced_factors A ha c
  have hpr := primitive_discriminant p q d k hp hc hd e A c b D A₀ c₀ ha he hA.symm hc'.symm hcop
  exact ⟨D, A₀, c₀, hA.symm, hc'.symm, greatest_of_relPrime ha hA.symm hc'.symm hcop,
    hcop, hpr, fun α β h ↦ pencil_relPrime hcop b α β h (hpr α)⟩

end KorasRussell.Discriminant
