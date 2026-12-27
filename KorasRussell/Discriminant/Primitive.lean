module

public import KorasRussell.Discriminant.Conjugates

/-!
# The primitive discriminant theorem

The expression of `x` need only belong to a polynomial decomposition of
the cylinder. In particular its leading coefficient can be a nonunit
square with repeated factors.
-/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T]

section Core

variable [IsDomain T] [CharZero T] [DecompositionMonoid T[X]]
    {P : T[X]} [IsDomain (Double P)] [UniqueFactorizationMonoid (Double P)]

/-- A primitive solution of the quadratic norm equation gives prime
conjugate factors and a prime discriminant in the coefficient ring. -/
theorem primitive_norm_prime (A c b D A₀ c₀ : T) (htwo : IsUnit (2 : T))
    (hprime : Prime P) (hunit : ∀ a : Double P, IsUnit a → a.im = 0)
    (ha : A ≠ 0) (hP : P = C (A ^ 2) * X ^ 2 + C c * X + C b)
    (hA : A = D * A₀) (hc : c = D * c₀) (hcop : IsRelPrime A₀ c₀) :
    Prime (linearFactor P A A₀ c₀) ∧ Prime (star (linearFactor P A A₀ c₀)) ∧
    IsRelPrime (linearFactor P A A₀ c₀) (star (linearFactor P A A₀ c₀)) ∧
    Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * b) := by
  let V := linearFactor P A A₀ c₀
  have ha₀ : A₀ ≠ 0 := right_ne_zero_of_mul (hA ▸ ha)
  have hn := norm_linearFactor A c b D A₀ c₀ hP hA hc
  have hdeg : P.natDegree = 2 := hP ▸ natDegree_quadratic (pow_ne_zero _ ha)
  have hrel := linearFactor_relPrime A A₀ c₀ htwo ha ha₀ hcop hprime hdeg
  have hv : Prime V := by
    refine prime_of_minimal V ?_ ?_ ?_ ?_ hrel
    · exact (linearFactor_re_degree A A₀ c₀ htwo ha ha₀).symm ▸ zero_lt_one
    · intro hu
      exact C_ne_zero.mpr (mul_ne_zero htwo.ne_zero ha₀) (hunit V hu)
    · rw [show V = linearFactor P A A₀ c₀ from rfl, hn, natDegree_C]
    · intro Z _ _
      exact (natDegree_C (2 * A₀)).le.trans (Nat.zero_le _)
  exact ⟨hv, (MulEquiv.prime_iff (QuadraticAlgebra.starAlgEquiv (a := P) (b := 0))).mpr hv, hrel,
    prime_of_norm V _ hn hv hrel⟩

end Core

section Cylinder

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Algebra K T]

omit [CharZero K] in
/-- Every translate of the marked coordinate is prime in the polynomial
presentation of the cylinder. -/
theorem marked_translate_prime (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (α : K) :
    Prime (e (marked K p q d k) - algebraMap K T[X] α) := by
  have h := (MulEquiv.prime_iff e).mpr ((base_factoriality K p q d k hp hc hd).2.2.2 α)
  rwa [map_sub, e.commutes] at h

/-- Primality of the primitive discriminant for every scalar translate. -/
theorem primitive_discriminant {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (A c b D A₀ c₀ : T)
    (ha : A ≠ 0) (he : e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b)
    (hA : A = D * A₀) (hc' : c = D * c₀) (hcop : IsRelPrime A₀ c₀) (α : K) :
    Prime (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α)) := by
  obtain ⟨hB, hf, _⟩ := base_factoriality K p q d k hp hc hd
  have := Function.Injective.isDomain e.symm e.symm.injective
  have := Function.Injective.isDomain (C : T →+* T[X]) C_injective
  have := e.toMulEquiv.uniqueFactorizationMonoid hf
  have : CharZero T := (RingHom.charZero_iff (algebraMap K T).injective).mp inferInstance
  have ht : IsUnit (2 : T) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero (α := K))).map (algebraMap K T)
  let P := e (marked K p q d k) - algebraMap K T[X] α
  have hP : P = C (A ^ 2) * X ^ 2 + C c * X + C (b - algebraMap K T α) := by
    unfold P
    rw [he, Polynomial.algebraMap_apply, map_sub, add_sub_assoc]
  obtain ⟨hdom, hfac, hu⟩ := double_cover p q d k hp hc hd e rfl α
  have hunit : ∀ a : Double P, IsUnit a → a.im = 0 := by
    intro a h
    obtain ⟨c, _, rfl⟩ := hu a h
    rfl
  exact (primitive_norm_prime A c (b - algebraMap K T α) D A₀ c₀ ht
    (marked_translate_prime p q d k hp hc hd e α) hunit ha hP hA hc' hcop).2.2.2

end Cylinder
end KorasRussell.Discriminant
