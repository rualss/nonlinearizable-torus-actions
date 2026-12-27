module

public import KorasRussell.CyclicCovers.Curves.QuadraticFibre

/-!
# Classification of the algebraic part for quadratic expressions

The degree comparison reduces every possible nontrivial extension to a
quadratic one. A squarefree radicand produces a centred norm equation. Its
leading terms force the leading coefficient to be a square, and any root
of the radicand identifies the vertical prime as a primitive discriminant.
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open KorasRussell.Discriminant
open KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.PolynomialCover.Curves

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
  {p q d n : ℕ} {a c b f : T}

theorem generic_quadratic_norm [IsDomain T]
    (e : Base K p q d n ≃ₐ[K] T[X]) {g : T[X]} (he : e (marked K p q d n) = g)
    (hg : 0 < g.natDegree) (hf : Prime f) (hx : Transcendental K (residue (C f) g)) :
    letI : (Ideal.span {C f}).IsPrime :=
      (Ideal.span_singleton_prime (prime_C_iff.mpr hf).ne_zero).mpr (prime_C_iff.mpr hf)
    let R := FibreField (C f)
    let F := K⟮residue (C f) g⟯
    let E := algebraicClosure F R
    let j := algebraMap T (FractionRing T)
    FiniteDimensional F E → Module.finrank F E = 2 →
    ∃ (P h : K[X]) (M N : (FractionRing T)[X]), Squarefree P ∧ 0 < P.natDegree ∧
      h ≠ 0 ∧ M^2 - aeval (g.map j) P * N^2 = aeval (g.map j) h * C (j f) := by
  have hf₀ := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf₀.ne_zero).mpr hf₀
  intro R F E j hfin h₂
  let L := FractionRing T
  let B := L[X]
  let S := FractionRing B
  let φ := (mapAlgHom (IsScalarTower.toAlgHom K T L)).comp e.toAlgHom
  have hφ (u) : φ u = (e u).map j := rfl
  let i := IsScalarTower.toAlgHom K B S
  have hi' : Function.Injective i := IsFractionRing.injective _ _
  have hn : (g.map j).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective _ _)]
    exact hg.ne'
  have ht : Transcendental K (g.map j) :=
    Transcendental.restrictScalars (algebraMap K L).injective
      (Polynomial.transcendental _ hn (mem_nonZeroDivisors_of_ne_zero
        (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hn)))))
  have ht' : Transcendental K (i (g.map j)) := by
    rw [transcendental_iff] at ht ⊢
    intro P h
    rw [aeval_algHom_apply,map_eq_zero_iff i hi'] at h
    exact ht P h
  have hu : φ (e.symm (C f)) = C (j f) := by rw [hφ,e.apply_symm_apply,map_C]
  have hu' : φ (e.symm (C f)) ≠ 0 := by
    rw [hu]
    exact C_ne_zero.mpr ((map_eq_zero_iff j (IsFractionRing.injective _ _)).not.mpr hf.ne_zero)
  obtain ⟨χ,hk,hfrac⟩ := residue_point e he hf hx.ne_zero
  have hτ : AdjoinSimple.gen K (residue (C f) g) ≠ 0 := fun h ↦ hx.ne_zero (congrArg Subtype.val h)
  obtain ⟨P,h,M,N,hP,hp,-,hh,hMN⟩ := norm_on_cylinder hx φ (by rw [hφ,he]) i hi' ht'
    _ hu' χ hτ hk hfrac E h₂
  exact ⟨P,h,M,N,hP,hp,hh,by rwa [hu] at hMN⟩

theorem root_from_norm (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (e : Base K p q d n ≃ₐ[K] T[X]) (ha : a ≠ 0)
    (he : e (marked K p q d n) = C a * X^2 + C c * X + C b) (hf : Prime f)
    {P h : K[X]} {M N : (FractionRing T)[X]}
    (hP : Squarefree P) (hpos : 0 < P.natDegree) (hh : h ≠ 0)
    (hMN : let j := algebraMap T (FractionRing T)
           let g := (e (marked K p q d n)).map j
           M^2 - aeval g P * N^2 = aeval g h * C (j f)) :
    ∃ α : K, IsSquare (residue (C f) (e (marked K p q d n)) -
      algebraMap K (FibreField (C f)) α) := by
  obtain ⟨_,_,_,_⟩ := coefficient_properties p q d n hp hc hd e
  let L := FractionRing T
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  let j := algebraMap T L
  let g := e (marked K p q d n)
  have he' : g.map j = quadratic (j a) (j c) (j b) := by
    unfold g
    simp only [he,Polynomial.map_add,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,quadratic]
  have ha' := (map_eq_zero_iff j (IsFractionRing.injective _ _)).not.mpr ha
  have hD (z : K) : ¬ IsSquare (eval (algebraMap K L z) (delta (j a) (j c) (j b))) := by
    apply delta_nonsquare ha'
    have hz := marked_translate_prime p q d n hp hc hd e z
    rw [Polynomial.algebraMap_apply] at hz
    have H := prime_fraction_polynomial hz (by rw [natDegree_sub_C, he, natDegree_quadratic ha]; decide)
    rw [Polynomial.map_sub,map_C,← IsScalarTower.algebraMap_apply] at H
    rw [← he']
    exact H
  have hnf : ¬ IsSquare (j f) := fun h ↦ hf.not_isSquare (square_of_fraction h)
  change M^2 - aeval (g.map j) P * N^2 = aeval (g.map j) h * C (j f) at hMN
  rw [he'] at hMN
  obtain ⟨U,V,u,hu,hUV⟩ := centred_norm ha' hD hnf hP hpos hh hMN
  have hn := mul_ne_zero ((map_eq_zero_iff _ (algebraMap K L).injective).not.mpr hu)
    ((map_eq_zero_iff j (IsFractionRing.injective _ _)).not.mpr hf.ne_zero)
  have hs : IsSquare a := square_of_fraction (leading_square ha' hn hpos hUV)
  rw [isSquare_iff_exists_sq] at hs
  obtain ⟨A,hA⟩ := hs
  have hA' : A ≠ 0 := fun h ↦ ha (by rw [hA,h,sq,zero_mul])
  obtain ⟨D,A₀,c₀,hA₀,hc₀,hcop⟩ := primitive_pair A c
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_root P (by
    simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hpos.ne')
  have hp' := primitive_discriminant p q d n hp hc hd e A c b D A₀ c₀ hA'
    (by rwa [← hA]) hA₀ hc₀ hcop α
  have hass := detect_prime hf hA hA' hA₀ hc₀ α hp' (root_square_class hu hUV hα)
  exact ⟨α,(discriminant_equivalence hp hc hd e ha he hf α).mpr
    ⟨A,D,A₀,c₀,hA,hA₀,hc₀,hcop,hass⟩⟩

/-- Classification of all algebraic elements of the residue function
field in a quadratic expression for x. The residue degree of the marked
function is allowed to drop to zero. -/
theorem quadratic_part {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (a c b : T) (ha : a ≠ 0)
    (he : e (marked K p q d k) = C a * X ^ 2 + C c * X + C b) (f : T) (hf : Prime f) :
    letI : (Ideal.span {C f}).IsPrime :=
      (Ideal.span_singleton_prime (prime_C_iff.mpr hf).ne_zero).mpr (prime_C_iff.mpr hf)
    let R := FibreField (C f)
    let x := residue (C f) (e (marked K p q d k))
    let F := K⟮x⟯
    let E := algebraicClosure F R
    (E ≠ ⊥ ↔ ∃ α : K, IsSquare (x - algebraMap K R α)) ∧
    (∀ α : K, IsSquare (x - algebraMap K R α) ↔
      ∃ A D A₀ c₀ : T, a = A^2 ∧ A = D * A₀ ∧ c = D * c₀ ∧ IsRelPrime A₀ c₀ ∧
        Associated f (c₀^2 - 4 * A₀^2 * (b - algebraMap K T α))) ∧
    ∀ (α : K) (z : R), z^2 = x - algebraMap K R α →
      E = F⟮z⟯ ∧ Module.finrank F E = 2 := by
  have := (coefficient_properties p q d k hp hc hd e).1
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  intro R x F E
  let g := e (marked K p q d k)
  have hg : g.natDegree = 2 := by unfold g;rw [he,natDegree_quadratic ha]
  have hg' : 0 < g.natDegree := by rw [hg];decide
  obtain ⟨hx,hfin,hdiv⟩ := algebraic_degree p q d k hp hc hd e g rfl hg' f hf
  have hle : Module.finrank F E ≤ 2 := (Nat.le_of_dvd hg' hdiv).trans_eq hg
  refine ⟨⟨fun hn ↦ ?_,?_⟩,discriminant_equivalence hp hc hd e ha he hf,
    fun _ _ hz ↦ square_root_generates hx hz hfin hle⟩
  · have hn' : Module.finrank F E ≠ 1 := mt finrank_eq_one_iff.mp hn
    have := Module.finrank_pos (R := F) (M := E)
    have h₂ : Module.finrank F E = 2 := by omega
    obtain ⟨P,h,M,N,hP,hpos,hh,hMN⟩ := generic_quadratic_norm e rfl hg' hf hx hfin h₂
    exact root_from_norm hp hc hd e ha he hf hP hpos hh hMN
  · rintro ⟨α,z,hz⟩ hn
    rw [← sq] at hz
    have h₂ := (square_root_generates hx hz.symm hfin hle).2
    exact (by decide : (1 : ℕ) ≠ 2) ((finrank_eq_one_iff.mpr hn).symm.trans h₂)

end KorasRussell.PolynomialCover.Curves
