module

public import KorasRussell.CyclicCovers.Curves.AlgebraicDegree

/-! # A quadratic norm equation over the generic marked fibre -/

@[expose] public section

noncomputable section

open MvPolynomial

namespace KorasRussell.PolynomialCover.Curves

variable {ι k E : Type*} [Field k] [CharZero k] [Field E] [Algebra k E]
  [FiniteDimensional k E] [IsGalois k E]

theorem quadratic_involution (h : Module.finrank k E = 2) :
    ∃ σ : E ≃ₐ[k] E, σ ≠ 1 ∧ ∀ φ : E →ₐ[k] E, φ = AlgHom.id k E ∨ φ = σ.toAlgHom := by
  classical
  have hc : Fintype.card (E →ₐ[k] E) = 2 :=
    (AlgHom.card_of_splits k E E (Normal.splits inferInstance)).trans h
  let e := AlgHom.id k E
  obtain ⟨s,hs⟩ := Finset.card_eq_one.mp
    (show (Finset.univ.erase e).card = 1 from by rw [Finset.card_erase_of_mem
      (Finset.mem_univ _),Finset.card_univ,hc])
  have he (f : E →ₐ[k] E) : f ≠ e ↔ f = s := by
    have H := congrArg (fun S : Finset (E →ₐ[k] E) ↦ f ∈ S) hs
    simpa using H
  let σ := AlgEquiv.ofBijective s (AlgHom.normal_bijective k E E s)
  refine ⟨σ,fun hσ ↦ (he s).mpr rfl ?_,fun f ↦ or_iff_not_imp_left.mpr (he f).mp⟩
  exact congrArg AlgEquiv.toAlgHom hσ

omit [CharZero k] [FiniteDimensional k E] [IsGalois k E] in
theorem involution_twice (σ : E ≃ₐ[k] E) (hn : σ ≠ 1)
    (hσ : ∀ φ : E →ₐ[k] E, φ = AlgHom.id k E ∨ φ = σ.toAlgHom) (x : E) :
    σ (σ x) = x := by
  rcases hσ σ.symm.toAlgHom with h|h
  · have hs : σ.symm = 1 := AlgEquiv.coe_toAlgHom_injective h
    exact (hn (by rw [← σ.symm_symm,hs];rfl)).elim
  · exact (congrArg σ (show σ x = σ.symm x from (DFunLike.congr_fun h x).symm)).trans
      (σ.apply_symm_apply x)

omit [FiniteDimensional k E] [IsGalois k E] [CharZero k] in
theorem fixed_descent [IsGalois k E] (σ : E ≃ₐ[k] E)
    (hσ : ∀ φ : E →ₐ[k] E, φ = AlgHom.id k E ∨ φ = σ.toAlgHom)
    {x : E} (hx : σ x = x) : ∃ t : k, algebraMap k E t = x := by
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr
  intro τ
  rcases hσ τ.toAlgHom with h|h
  · exact DFunLike.congr_fun h x
  · exact (DFunLike.congr_fun h x).trans hx

omit [FiniteDimensional k E] in
theorem trace_zero_generator (σ : E ≃ₐ[k] E) (hn : σ ≠ 1)
    (hσ : ∀ φ : E →ₐ[k] E, φ = AlgHom.id k E ∨ φ = σ.toAlgHom) :
    ∃ (η : E) (r : k), η ≠ 0 ∧ σ η = -η ∧ η^2 = algebraMap k E r ∧ ¬ IsSquare r := by
  have : CharZero E := (RingHom.charZero_iff (algebraMap k E).injective).mp inferInstance
  obtain ⟨z,hz⟩ : ∃ z, σ z ≠ z := by
    by_contra! h
    exact hn (AlgEquiv.ext h)
  let η := z - σ z
  have hη : η ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have he : σ η = -η := by
    rw [show η = z - σ z from rfl, map_sub, involution_twice σ hn hσ,neg_sub]
  obtain ⟨r, hr⟩ := fixed_descent σ hσ (x := η^2) (by rw [map_pow,he,neg_sq])
  refine ⟨η,r,hη,he,hr.symm,?_⟩
  rintro ⟨a,ha⟩
  rw [ha,← sq,map_pow] at hr
  have hf : σ η = η := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hr.symm with h|h
    · rw [h,σ.commutes]
    · rw [h,map_neg,σ.commutes]
  rw [he] at hf
  exact hη (neg_eq_self.mp hf)

omit [FiniteDimensional k E] in
theorem generator_basis (σ : E ≃ₐ[k] E) (hn : σ ≠ 1)
    (hσ : ∀ φ : E →ₐ[k] E, φ = AlgHom.id k E ∨ φ = σ.toAlgHom)
    {η : E} (hη : η ≠ 0) (he : σ η = -η) (z : E) :
    ∃ u v : k, z = algebraMap k E u + η * algebraMap k E v := by
  have : CharZero E := (RingHom.charZero_iff (algebraMap k E).injective).mp inferInstance
  obtain ⟨u,hu⟩ := fixed_descent σ hσ (x := (z + σ z) / 2)
    (by rw [map_div₀,map_add,involution_twice σ hn hσ,map_ofNat,add_comm])
  obtain ⟨v,hv⟩ := fixed_descent σ hσ (x := (z - σ z) / (2 * η)) (by
    rw [map_div₀,map_sub,involution_twice σ hn hσ,map_mul,map_ofNat,he,mul_neg,
      ← neg_sub,neg_div_neg_eq])
  refine ⟨u,v,?_⟩
  rw [hu,hv]
  field_simp
  ring

omit [FiniteDimensional k E] [IsGalois k E] [CharZero k] in
theorem polynomial_basis {η : E}
    (h : ∀ z : E, ∃ u v : k, z = algebraMap k E u + η * algebraMap k E v)
    (Q : MvPolynomial ι E) :
    ∃ U V : MvPolynomial ι k,
      Q = map (algebraMap k E) U + C η * map (algebraMap k E) V := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    obtain ⟨u,v,hu⟩ := h c
    exact ⟨C u,C v, by rw [map_C,map_C,hu,map_add,map_mul]⟩
  | add P Q hp hq =>
    obtain ⟨u,v,hu⟩ := hp
    obtain ⟨w,z,hw⟩ := hq
    exact ⟨u+w,v+z,by rw [hu,hw,map_add,map_add];ring⟩
  | mul_X P i hp =>
    obtain ⟨u,v,hu⟩ := hp
    exact ⟨u*X i,v*X i,by rw [hu,map_mul,map_mul,map_X];ring⟩

theorem quadratic_norm {Q : MvPolynomial ι E} {H : MvPolynomial ι k}
    (hd : Module.finrank k E = 2)
    (hQ : conjugateProduct k E Q = map (algebraMap k E) H) :
    ∃ (η : E) (r : k) (U V : MvPolynomial ι k),
      η^2 = algebraMap k E r ∧ ¬ IsSquare r ∧ U^2 - C r * V^2 = H := by
  obtain ⟨σ,hn,hσ⟩ := quadratic_involution hd
  obtain ⟨η,r,hη,he,hr,hns⟩ := trace_zero_generator σ hn hσ
  obtain ⟨U,V,hUV⟩ := polynomial_basis (generator_basis σ hn hσ hη he) Q
  refine ⟨η,r,U,V,hr,hns,map_injective _ (algebraMap k E).injective ?_⟩
  have hh : AlgHom.id k E ≠ σ.toAlgHom := fun h ↦ hn
    (AlgEquiv.coe_toAlgHom_injective h.symm)
  have heq : σ.toAlgHom.toRingHom.comp (algebraMap k E) = algebraMap k E :=
    RingHom.ext σ.commutes
  have hσ' : σ.toAlgHom.toRingHom η = -η := he
  rw [← hQ,conjugateProduct,Fintype.prod_eq_mul _ _ hh
    (fun f h ↦ ((hσ f).elim h.1 h.2).elim),
    show (AlgHom.id k E).toRingHom = RingHom.id E from rfl, map_id, hUV, map_add, map_mul,
    map_C, map_map, map_map, heq, hσ', map_neg, map_sub, map_mul, map_pow, map_pow,
    map_C, ← hr, map_pow]
  ring

end KorasRussell.PolynomialCover.Curves
