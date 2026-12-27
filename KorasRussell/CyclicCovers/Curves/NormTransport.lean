module

public import KorasRussell.CyclicCovers.Curves.TensorUnits
public import KorasRussell.CyclicCovers.Curves.GaloisProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.RingTheory.Multiplicity
public import KorasRussell.CyclicCovers.Splitting.Infinity

/-! # Comparing an equivariant norm with the product of conjugates -/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace KorasRussell.PolynomialCover.Curves

variable {ι k F Ω : Type*} [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]

/-- Any two embeddings into a normal algebraic extension differ by
an automorphism of the target over the base field. -/
theorem embeddings_conjugate [Normal k Ω] (s t : F →ₐ[k] Ω) :
    ∃ e : Ω ≃ₐ[k] Ω, ∀ x, e (s x) = t x := by
  let := s.toRingHom.toAlgebra
  have : IsScalarTower k F Ω := IsScalarTower.of_algebraMap_eq fun x ↦ (s.commutes x).symm
  let e := t.liftNormal Ω
  exact ⟨AlgEquiv.ofBijective e (AlgHom.normal_bijective k Ω Ω e), t.liftNormal_commutes Ω⟩

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra K Ω]

theorem unit_tensor {a : Ω} {b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsUnit (a ⊗ₜ[K] b) := by
  refine isUnit_iff_exists_inv.mpr ⟨a⁻¹ ⊗ₜ[K] b⁻¹, ?_⟩
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_inv_cancel₀ ha, mul_inv_cancel₀ hb,
    Algebra.TensorProduct.one_def]

theorem constant_ratio {a c : Ω} {b f : L} (hc : c ≠ 0) (hf : f ≠ 0)
    (h : a ⊗ₜ[K] b = c ⊗ₜ[K] f) :
    ∃ r : K, r ≠ 0 ∧ algebraMap K L r * b = f := by
  obtain ⟨ℓ,hℓ⟩ := Module.Projective.exists_dual_eq_one K hc
  have H := congrArg (fun z ↦ TensorProduct.lid K L (ℓ.rTensor L z)) h
  simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hℓ, map_one, one_mul,
    Algebra.smul_def] at H
  refine ⟨ℓ a,fun he ↦ hf ?_, H⟩
  rw [← H,he,map_zero,zero_mul]

theorem product_right (a : ι → Ω) (b : L) (s : Finset ι) :
    (∏ i ∈ s, a i ⊗ₜ[K] b) = (∏ i ∈ s, a i) ⊗ₜ[K] (b ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Finset.card_empty, pow_zero,
      Algebra.TensorProduct.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      ih, Algebra.TensorProduct.tmul_mul_tmul, pow_succ']

variable [Algebra K k] [IsScalarTower K k Ω]

/-- The Galois action on the first tensor factor. -/
def scalarAction (K L : Type*) [Field K] [Field L] [Algebra K L] [Algebra K Ω]
    [Algebra K k] [IsScalarTower K k Ω] (e : Ω ≃ₐ[k] Ω) :
    Ω ⊗[K] L ≃ₐ[K] Ω ⊗[K] L :=
  Algebra.TensorProduct.congr (e.restrictScalars K) (AlgEquiv.refl : L ≃ₐ[K] L)

theorem scalarAction_apply (e : Ω ≃ₐ[k] Ω) (a : Ω) (b : L) :
    scalarAction K L e (a ⊗ₜ[K] b) = e a ⊗ₜ[K] b := rfl

open MvPolynomial in
/-- Each conjugate has the same right tensor factor. Its power is the
right factor of the total product, up to a ground-field scalar. -/
theorem conjugate_power [FiniteDimensional k F] [Normal k Ω] [IsAlgClosed K]
    (s : F →ₐ[k] Ω) (q : MvPolynomial ι F) (N : MvPolynomial ι Ω →* Ω ⊗[K] L)
    (he : ∀ (e : Ω ≃ₐ[k] Ω) (r : MvPolynomial ι Ω),
      N (map e.toRingEquiv.toRingHom r) = scalarAction K L e (N r))
    {c : Ω} {f : L} (hc : c ≠ 0) (hf : f ≠ 0)
    (hp : N (conjugateProduct k Ω q) = c ⊗ₜ[K] f) :
    ∃ (a : Ω) (b : L) (r : K), a ≠ 0 ∧ r ≠ 0 ∧
      N (map s.toRingHom q) = a ⊗ₜ[K] b ∧
      algebraMap K L r * b ^ Fintype.card (F →ₐ[k] Ω) = f := by
  rw [conjugateProduct, map_prod] at hp
  have hu : IsUnit (N (map s.toRingHom q)) := isUnit_of_dvd_unit
    (Finset.dvd_prod_of_mem (fun σ : F →ₐ[k] Ω ↦ N (map σ.toRingHom q))
      (Finset.mem_univ s)) (hp.symm ▸ unit_tensor hc hf)
  obtain ⟨a,b,hab⟩ := tensor_unit_pure hu
  have ha : a ≠ 0 := by
    intro h
    apply hu.ne_zero
    rw [hab,h,TensorProduct.zero_tmul]
  choose E hE using fun σ : F →ₐ[k] Ω ↦ embeddings_conjugate s σ
  have H (σ : F →ₐ[k] Ω) : N (map σ.toRingHom q) = E σ a ⊗ₜ[K] b := by
    have hcomp : (E σ).toRingEquiv.toRingHom.comp s.toRingHom = σ.toRingHom :=
      RingHom.ext (hE σ)
    rw [← hcomp, ← map_map, he, hab, scalarAction_apply]
  simp only [H] at hp
  rw [product_right (fun σ ↦ E σ a), Finset.card_univ] at hp
  obtain ⟨r, hr,hr'⟩ := constant_ratio hc hf hp
  exact ⟨a,b,r,ha,hr,hab,hr'⟩

/-- The order at a prime of a power is a multiple of the exponent. -/
theorem degree_divides {T : Type*} [CommRing T] [IsDomain T] [IsIntegrallyClosed T]
    [Algebra K T] [IsAlgClosed K] {m n : ℕ} (hm : 0 < m) {f : T} (hf : Prime f)
    {r : K} (hr : r ≠ 0) {b : FractionRing T}
    (h : algebraMap K (FractionRing T) r * b ^ m = algebraMap T (FractionRing T) f ^ n) :
    m ∣ n := by
  obtain ⟨a,ha⟩ := (Splitting.power_quotient_iff (a := f ^ n) hr hm).mp ⟨b, by
    rw [eq_div_iff ((map_eq_zero_iff _ (algebraMap K (FractionRing T)).injective).not.mpr hr),
      mul_comm, _root_.map_pow, h]⟩
  have H := congrArg (multiplicity f) ha
  rw [multiplicity_pow hf, multiplicity_pow_self_of_prime hf] at H
  exact ⟨_,H.symm⟩

end KorasRussell.PolynomialCover.Curves
