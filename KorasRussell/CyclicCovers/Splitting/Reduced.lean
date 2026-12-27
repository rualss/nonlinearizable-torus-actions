module

public import KorasRussell.CyclicCovers.Splitting.Decomposition
public import KorasRussell.CyclicCovers.Coefficients
public import KorasRussell.Discriminant.Primitive

/-! # Reduced vertical fibres for arbitrary polynomial covers -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue residue_kernel marked_translate_prime)

namespace KorasRussell.PolynomialCover.Splitting

variable {K L : Type*} [Field K] [IsAlgClosed K] [Field L]

/-- Every nonzero polynomial in one scalar variable is coprime to a
scalar polynomial shifted by a nonconstant element of the extension. -/
theorem coprime_shift (φ : K →+* L) (Q : K[X]) (a : L) (ha : ∀ c : K, a ≠ φ c)
    (F : K[X]) (hf : F ≠ 0) : IsCoprime (F.map φ) (Q.map φ - C a) := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hf rfl).elim
  | unit u hu =>
    exact IsCoprime.of_isCoprime_of_dvd_left isCoprime_one_left (hu.map (mapRingHom φ)).dvd
  | mul b i hb hi ih =>
    rw [Polynomial.map_mul]
    apply IsCoprime.mul_left _ (ih hb)
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root i (degree_pos_of_irreducible hi).ne'
    have hdiv := Polynomial.map_dvd φ
      ((irreducible_X_sub_C c).dvd_symm hi (dvd_iff_isRoot.mpr hc))
    rw [Polynomial.map_sub, map_X, map_C] at hdiv
    apply IsCoprime.of_isCoprime_of_dvd_left _ hdiv
    apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, eval_map, eval₂_at_apply, sub_eq_zero]
    exact Ne.symm (ha _)

variable [CharZero K]

theorem squarefree_shift (φ : K →+* L) (Q : K[X]) (hQ : 0 < Q.natDegree)
    (a : L) (ha : ∀ c : K, a ≠ φ c) : Squarefree (Q.map φ - C a) := by
  apply Polynomial.Separable.squarefree
  unfold Polynomial.Separable
  rw [map_sub, derivative_C, sub_zero, derivative_map]
  exact (coprime_shift φ Q a ha (derivative Q) (derivative_ne_zero.mpr hQ.ne')).symm

variable {T : Type*} [CommRing T] [Algebra K T]

theorem fibre_squarefree [IsDomain T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)
    {f : T} (hf : Prime f) :
    Squarefree ((Q.map (algebraMap K T[X]) - C g).map (residue (C f))) := by
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  rw [Polynomial.map_sub, Polynomial.map_map, map_C]
  apply squarefree_shift _ Q hQ
  intro c heq
  have hdiv : C f ∣ g - algebraMap K T[X] c := by
    rw [← residue_kernel hf', map_sub, sub_eq_zero]
    exact heq
  have hpr := marked_translate_prime p q d k hp hc hd e c
  rw [he] at hpr
  have hle := natDegree_le_of_dvd (hf'.irreducible.dvd_symm hpr.irreducible hdiv) hf'.ne_zero
  rw [Polynomial.algebraMap_apply, natDegree_sub_C, natDegree_C] at hle
  exact hg.not_ge hle

omit [CharZero K] [IsAlgClosed K] in
theorem pullback_degree [Nontrivial T] (g : T[X]) (Q : K[X]) :
    (Q.map (algebraMap K T[X]) - C g).natDegree = Q.natDegree := by
  rw [natDegree_sub_C, natDegree_map]

omit [CharZero K] [IsAlgClosed K] in
theorem pullback_leading_unit [Nontrivial T] (g : T[X]) (Q : K[X]) (hQ : 0 < Q.natDegree) :
    IsUnit (Q.map (algebraMap K T[X]) - C g).leadingCoeff := by
  rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_map_of_injective (algebraMap K T[X]).injective]
  · exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ))).map _
  · apply degree_C_le.trans_lt
    rwa [← natDegree_pos_iff_degree_pos, natDegree_map]

omit [CharZero K] [IsAlgClosed K] in
theorem component_count_pos [IsDomain T] (g : T[X]) (Q : K[X]) (hQ : 0 < Q.natDegree)
    {f : T} (hf : Prime f) :
    Finite (components (Q.map (algebraMap K T[X]) - C g) (C f)) ∧ 0 < fibreCount Q g f := by
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  let P := Q.map (algebraMap K T[X]) - C g
  have hdeg : 0 < (P.map (residue (C f))).natDegree := by
    rw [natDegree_map_eq_of_isUnit_leadingCoeff _ (pullback_leading_unit g Q hQ),
      pullback_degree]
    exact hQ
  have := factors_finite (ne_zero_of_natDegree_gt hdeg)
  have := factors_nonempty hdeg
  exact ⟨inferInstance, Nat.card_pos⟩

/-- All vertical fibres are reduced, and their generic components are
nonempty and finite. -/
theorem reduced_vertical {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)
    (f : T) (hf : Prime f) :
    Squarefree (algebraMap T (Pullback Q g) f) ∧ 0 < fibreCount Q g f := by
  have := (coefficient_properties p q d k hp hc hd e).1
  have := (pullback_of_equiv p q d k e he Q hp hc hd (ne_zero_of_natDegree_gt hQ)).1
  have hs := fibre_squarefree p q d k hp hc hd e g Q he hg hQ hf
  exact ⟨squarefree_vertical_scalar (prime_C_iff.mpr hf) (by rwa [pullback_degree])
    (pullback_leading_unit g Q hQ) hs, (component_count_pos g Q hQ hf).2⟩

theorem vertical_factors (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)
    (f : T) (hf : Prime f) :
    Nonempty (Vertical (algebraMap T (Pullback Q g)) f
      (components (Q.map (algebraMap K T[X]) - C g) (C f))) := by
  have := (coefficient_properties p q d k hp hc hd e).1
  have := (pullback_of_equiv p q d k e he Q hp hc hd (ne_zero_of_natDegree_gt hQ)).2.1
  have hs := fibre_squarefree p q d k hp hc hd e g Q he hg hQ hf
  exact vertical_decomposition hf (by rwa [pullback_degree]) (pullback_leading_unit g Q hQ) hs

end KorasRussell.PolynomialCover.Splitting
