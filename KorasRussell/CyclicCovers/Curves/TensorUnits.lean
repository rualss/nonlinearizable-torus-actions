module

public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Nontrivial
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Units after extending an algebraically closed field

Expand an invertible tensor and its inverse in a basis on the left. Products of
their right coefficients belong to every valuation ring containing the ground
field, by normalisation and specialisation to a closed point. Consequently they
are scalars, even for transcendental field extensions.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace KorasRussell.PolynomialCover.Curves

universe u

variable {K : Type*} {A : Type u} {L : Type*} [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A] [Algebra K A]
  [Field L] [Algebra K L]

theorem specialisation_zero {S : Type*} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    {v : S} (hv : ¬ IsUnit v) : ∃ φ : S →ₐ[K] K, φ v = 0 := by
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (Ideal.span {v})
    (mt Ideal.span_singleton_eq_top.mp hv)
  let := Ideal.Quotient.field M
  have := finite_of_finite_type_of_isJacobsonRing K (S ⧸ M)
  let e := AlgEquiv.ofBijective (Algebra.ofId K (S ⧸ M))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K M), ?_⟩
  change e.symm (Ideal.Quotient.mk M v) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton v))), map_zero]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [IsDomain A] [IsAlgClosed K] in
private lemma specialisation_ne_zero {S : Type*} [CommRing S] [Algebra K S]
    {a : ι → A} (ha : LinearIndependent K a) (b : ι → S) (hb : ∃ i, b i = 1)
    (φ : S →ₐ[K] K) :
    (Algebra.TensorProduct.rid K K A)
      ((Algebra.TensorProduct.map (AlgHom.id K A) φ) (∑ i, a i ⊗ₜ[K] b i)) ≠ 0 := by
  simp only [map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.rid_tmul]
  obtain ⟨i, hi⟩ := hb
  intro h
  have := Fintype.linearIndependent_iff.mp ha (fun i ↦ φ (b i)) h i
  rw [hi, map_one] at this
  exact one_ne_zero this

private lemma specialisation_unit {S : Type*} [CommRing S] [Algebra K S] [Algebra.FiniteType K S]
    {a : ι → A} {c : κ → A} (ha : LinearIndependent K a) (hc : LinearIndependent K c)
    (b : ι → S) (d : κ → S) (hb : ∃ i, b i = 1) (hd : ∃ j, d j = 1)
    (v : S) (h : (∑ i, a i ⊗ₜ[K] b i) * (∑ j, c j ⊗ₜ[K] d j) = 1 ⊗ₜ[K] v) :
    IsUnit v := by
  by_contra hv
  obtain ⟨φ, hφ⟩ := specialisation_zero (K := K) hv
  have H := congrArg (fun z ↦ Algebra.TensorProduct.rid K K A
    (Algebra.TensorProduct.map (AlgHom.id K A) φ z)) h
  simp only [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    Algebra.TensorProduct.rid_tmul, hφ, zero_smul] at H
  exact mul_ne_zero (specialisation_ne_zero ha b hb φ) (specialisation_ne_zero hc d hd φ) H

private lemma normalised_unit {a : ι → A} {c : κ → A} (ha : LinearIndependent K a)
    (hc : LinearIndependent K c) (b : ι → L) (d : κ → L) (hb : ∃ i, b i = 1)
    (hd : ∃ j, d j = 1) (v : L)
    (h : (∑ i, a i ⊗ₜ[K] b i) * (∑ j, c j ⊗ₜ[K] d j) = 1 ⊗ₜ[K] v)
    (S : Subalgebra K L) (hS : ∀ i, b i ∈ S) (hT : ∀ j, d j ∈ S) (hv : v ∈ S) :
    IsUnit (⟨v, hv⟩ : S) := by
  let s := insert v (Set.range b ∪ Set.range d)
  let R := Algebra.adjoin K s
  have : Algebra.FiniteType K R := R.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr
    ⟨s, ((Set.finite_range b).union (Set.finite_range d)).insert v, rfl⟩)
  have incl : R ≤ S := Algebra.adjoin_le (by
    rintro u (rfl | (⟨i, rfl⟩ | ⟨j, rfl⟩))
    · exact hv
    · exact hS i
    · exact hT j)
  let B : ι → R := fun i ↦ ⟨b i, Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inl (Set.mem_range_self i)))⟩
  let D : κ → R := fun j ↦ ⟨d j, Algebra.subset_adjoin (Set.mem_insert_of_mem _
    (Or.inr (Set.mem_range_self j)))⟩
  let V : R := ⟨v, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hi : Function.Injective (Algebra.TensorProduct.map (AlgHom.id K A) R.val) :=
    Module.Flat.lTensor_preserves_injective_linearMap R.val.toLinearMap Subtype.val_injective
  have hBD : (∑ i, a i ⊗ₜ[K] B i) * (∑ j, c j ⊗ₜ[K] D j) = 1 ⊗ₜ[K] V := by
    apply hi
    simp only [map_mul, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact h
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, hj⟩ := hd
  exact (specialisation_unit ha hc B D ⟨i, Subtype.ext hi⟩ ⟨j, Subtype.ext hj⟩ V hBD).map
    (Subalgebra.inclusion incl)

omit [IsAlgClosed K] [Algebra K L] in
theorem valuation_maximum (V : ValuationSubring L) (b : ι → L) (hb : ∃ i, b i ≠ 0) :
    ∃ B, B ≠ (0 : L) ∧ (∃ i, b i / B = 1) ∧ ∀ i, b i / B ∈ V := by
  obtain ⟨i, hi⟩ := hb
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j ↦ V.valuation (b j))
    ⟨i, Finset.mem_univ _⟩
  have H (k) : ∃ u : V, (u : L) * b j = b k :=
    (V.valuation_le_iff _ _).mp (hj k (Finset.mem_univ _))
  have hj0 : b j ≠ 0 := by
    obtain ⟨u, hu⟩ := H i
    intro e
    rw [e, mul_zero] at hu
    exact hi hu.symm
  refine ⟨b j, hj0, ⟨j, div_self hj0⟩, fun k ↦ ?_⟩
  obtain ⟨u, hu⟩ := H k
  rw [← hu, mul_div_cancel_right₀ _ hj0]
  exact u.property

omit [IsAlgClosed K] [IsDomain A] in
private lemma normalise_sum (a : ι → A) (b : ι → L) (B : L) :
    (∑ i, a i ⊗ₜ[K] (b i / B)) = (∑ i, a i ⊗ₜ[K] b i) * (1 ⊗ₜ[K] B⁻¹) := by
  simp only [Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, div_eq_mul_inv]

private lemma coeff_product_integral {a : ι → A} {c : κ → A} (ha : LinearIndependent K a)
    (hc : LinearIndependent K c) (b : ι → L) (d : κ → L) (hb : ∃ i, b i ≠ 0)
    (hd : ∃ j, d j ≠ 0)
    (h : (∑ i, a i ⊗ₜ[K] b i) * (∑ j, c j ⊗ₜ[K] d j) = 1) (i : ι) (j : κ) :
    b i * d j ∈ integralClosure K L := by
  by_contra hn
  obtain ⟨V, hV, hnot⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure K L).toSubring) hn
  let S : Subalgebra K L := ⟨V.toSubring.toSubsemiring,
    fun k ↦ hV ((integralClosure K L).algebraMap_mem k)⟩
  obtain ⟨B, hB, hB1, hBi⟩ := valuation_maximum V b hb
  obtain ⟨D, hD, hD1, hDj⟩ := valuation_maximum V d hd
  have hBD : B * D ∉ V := by
    intro H
    apply hnot
    have := mul_mem (mul_mem (hBi i) (hDj j)) H
    rwa [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero hB hD)] at this
  have hinv : (B * D)⁻¹ ∈ S := (V.mem_or_inv_mem _).resolve_left hBD
  have H : (∑ i, a i ⊗ₜ[K] (b i / B)) * (∑ j, c j ⊗ₜ[K] (d j / D)) =
      1 ⊗ₜ[K] (B * D)⁻¹ := by
    rw [normalise_sum, normalise_sum, mul_mul_mul_comm, h, one_mul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_inv]
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp
    (normalised_unit ha hc _ _ hB1 hD1 _ H S hBi hDj hinv)
  have he : (B * D)⁻¹ * (u : L) = 1 := congrArg Subtype.val hu
  have ue : (u : L) = B * D := ((inv_mul_eq_one₀ (mul_ne_zero hB hD)).mp he).symm
  exact hBD (ue ▸ (show (u : L) ∈ V from u.property))

omit [IsDomain A] [IsAlgClosed K] in
private lemma basis_sum {x : A ⊗[K] L} (hx : x ≠ 0) :
    ∃ (ι : Type u) (_ : Fintype ι) (a : ι → A) (b : ι → L),
      LinearIndependent K a ∧ (∃ i, b i ≠ 0) ∧ (∑ i, a i ⊗ₜ[K] b i) = x := by
  classical
  let e := Module.Free.chooseBasis K A
  obtain ⟨b, hb⟩ := TensorProduct.eq_repr_basis_left e x
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at hb
    exact hx hb.symm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hb0
  refine ⟨↥b.support, inferInstance, e ∘ Subtype.val, b ∘ Subtype.val,
    e.linearIndependent.comp _ Subtype.val_injective, ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩, ?_⟩
  exact (Finset.sum_attach b.support (fun i ↦ e i ⊗ₜ[K] b i)).trans hb

/-- Units of a domain over an algebraically closed field after any extension
of the ground field are pure tensors. -/
theorem tensor_unit_pure {x : A ⊗[K] L} (hx : IsUnit x) :
    ∃ (a : A) (b : L), x = a ⊗ₜ[K] b := by
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hx
  have hy0 : y ≠ 0 := right_ne_zero_of_mul_eq_one hy
  obtain ⟨ι, _, a, b, ha, hb, ex⟩ := basis_sum hx.ne_zero
  obtain ⟨κ, _, c, d, hc, hd, ey⟩ := basis_sum hy0
  rw [← ex, ← ey] at hy
  obtain ⟨j, hj⟩ := hd
  have h (i : ι) : ∃ t : K, algebraMap K L t = b i * d j := by
    obtain ⟨t, ht⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
      (K := integralClosure K L)).2 ⟨_, coeff_product_integral ha hc b d hb ⟨j, hj⟩ hy i j⟩
    exact ⟨t, congrArg Subtype.val ht⟩
  choose t ht using h
  refine ⟨∑ i, t i • a i, (d j)⁻¹, ?_⟩
  rw [← ex, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TensorProduct.smul_tmul, Algebra.smul_def, ht, mul_inv_cancel_right₀ hj]

/-- The tensor product of a domain and a field over an algebraically closed
field remains a domain. -/
theorem tensor_domain (K A L : Type*) [Field K] [IsAlgClosed K] [CommRing A] [IsDomain A]
    [Algebra K A] [Field L] [Algebra K L] : IsDomain (A ⊗[K] L) := by
  refine @NoZeroDivisors.to_isDomain _ _ _ ?_
  constructor
  intro x y he
  change x * y = 0 at he
  by_contra! h
  obtain ⟨ι, _, a, b, ha, ⟨i, hi⟩, ex⟩ := basis_sum h.1
  obtain ⟨κ, _, c, d, hc, ⟨j, hj⟩, ey⟩ := basis_sum h.2
  have H : (∑ k, a k ⊗ₜ[K] (b k / b i)) * (∑ k, c k ⊗ₜ[K] (d k / d j)) = 1 ⊗ₜ[K] (0 : L) := by
    rw [normalise_sum, normalise_sum, ex, ey, mul_mul_mul_comm, he,
      zero_mul, TensorProduct.tmul_zero]
  have hu := normalised_unit ha hc _ _ ⟨i, div_self hi⟩ ⟨j, div_self hj⟩ _ H
    (⊤ : Subalgebra K L) (fun _ ↦ trivial) (fun _ ↦ trivial) trivial
  exact not_isUnit_zero hu

end KorasRussell.PolynomialCover.Curves

