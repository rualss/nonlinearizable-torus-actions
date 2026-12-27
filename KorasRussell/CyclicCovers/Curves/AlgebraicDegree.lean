module

public import KorasRussell.CyclicCovers.Curves.FactorAtPrime
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Degree of the algebraic part over the marked function field

Over every vertical prime the maximal algebraic extension of the marked
function field is finite of degree dividing the original w-degree. The
argument uses no smooth compactification or divisor class group.
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open KorasRussell.Discriminant (residue residue_kernel marked_translate_prime)

namespace KorasRussell.PolynomialCover.Curves

variable {K k F R T : Type*} [Field K] [IsAlgClosed K] [Field k] [CharZero k]
  [Field F] [Field R] [Algebra K k] [Algebra k R] [Algebra K R] [IsScalarTower K k R]
  [Algebra k F] [FiniteDimensional k F]
  [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra K T]

theorem subextension_degree {p q d n : ℕ} {τ : k} (hτ : τ ≠ 0)
    {g : (FractionRing T)[X]} (hg : 0 < g.natDegree) {f : T} (hf : Prime f)
    (φ : Base K p q d n →ₐ[K] (FractionRing T)[X]) (hφ : φ (marked K p q d n) = g)
    {u : Base K p q d n} (hu : φ u = C (algebraMap T _ f))
    (χ : MvPolynomial (Vars n) k →ₐ[k] R)
    (hk : ∀ a, χ a = 0 ↔ substitute p q d n K hτ u ∣ a)
    (hfrac : ∀ x : R, ∃ a b, χ b ≠ 0 ∧ χ b * x = χ a)
    (s : F →ₐ[k] R) : Module.finrank k F ∣ g.natDegree := by
  let M := AlgebraicClosure R
  let Ω := algebraicClosure k M
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  let j := IsScalarTower.toAlgHom k R M
  let σ₀ : F →ₐ[k] Ω := (j.comp s).codRestrict Ω.toSubalgebra (fun x ↦
    mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := k) x).map (j.comp s)))
  have he := positions_over_base (Ω := Ω) hτ hg φ hφ u
  rw [hu] at he
  have hf' := (map_eq_zero_iff _ (IsFractionRing.injective T (FractionRing T))).not.mpr hf.ne_zero
  obtain ⟨_,_,_,_,_,_,_,hr,_,_,hb⟩ :=
    factor_norms hg hf' he χ hk hfrac Ω.val j s σ₀ (fun _ ↦ rfl)
  rw [AlgHom.card] at hb
  exact degree_divides Module.finrank_pos hf hr hb

theorem maximal_degree {p q d n : ℕ} {τ : k} (hτ : τ ≠ 0)
    {g : (FractionRing T)[X]} (hg : 0 < g.natDegree) {f : T} (hf : Prime f)
    (φ : Base K p q d n →ₐ[K] (FractionRing T)[X]) (hφ : φ (marked K p q d n) = g)
    {u : Base K p q d n} (hu : φ u = C (algebraMap T _ f))
    (χ : MvPolynomial (Vars n) k →ₐ[k] R)
    (hk : ∀ a, χ a = 0 ↔ substitute p q d n K hτ u ∣ a)
    (hfrac : ∀ x : R, ∃ a b, χ b ≠ 0 ∧ χ b * x = χ a) :
    FiniteDimensional k (algebraicClosure k R) ∧
      Module.finrank k (algebraicClosure k R) ∣ g.natDegree := by
  let E := algebraicClosure k R
  have hd : FiniteDimensional k E := by
    by_contra hn
    obtain ⟨L, _, hL⟩ := exists_lt_finrank_of_infinite_dimensional hn g.natDegree
    have H := subextension_degree hτ hg hf φ hφ hu χ hk hfrac (E.val.comp L.val)
    exact hL.not_ge (Nat.le_of_dvd hg H)
  exact ⟨hd,subextension_degree hτ hg hf φ hφ hu χ hk hfrac E.val⟩

omit [IsIntegrallyClosed T] in
theorem residue_transcendental {p q d n : ℕ} (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d n ≃ₐ[K] T[X]) {g : T[X]}
    (he : e (marked K p q d n) = g) (hg : 0 < g.natDegree)
    {f : T} (hf : Prime f) : Transcendental K (residue (C f) g) := by
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  intro h
  obtain ⟨c,hc'⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K)
    (K := algebraicClosure K (Splitting.FibreField (C f)))).2
    ⟨_,mem_algebraicClosure_iff.mpr h⟩
  have hdiv : C f ∣ g - algebraMap K T[X] c := by
    rw [← residue_kernel hf', map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hc').symm
  have hpr := marked_translate_prime p q d n hp hc hd e c
  rw [he] at hpr
  have hle := natDegree_le_of_dvd (hf'.irreducible.dvd_symm hpr.irreducible hdiv) hf'.ne_zero
  rw [Polynomial.algebraMap_apply, natDegree_sub_C, natDegree_C] at hle
  exact hg.not_ge hle

omit [IsAlgClosed K] [IsIntegrallyClosed T] [IsDomain T] in
theorem residue_point {p q d n : ℕ} (e : Base K p q d n ≃ₐ[K] T[X]) {g : T[X]}
    (he : e (marked K p q d n) = g) {f : T} (hf : Prime f) (h₀ : residue (C f) g ≠ 0) :
    letI : (Ideal.span {C f}).IsPrime :=
      (Ideal.span_singleton_prime (prime_C_iff.mpr hf).ne_zero).mpr (prime_C_iff.mpr hf)
    let R := Splitting.FibreField (C f)
    let x := residue (C f) g
    let τ := AdjoinSimple.gen K x
    let hτ : τ ≠ 0 := fun h ↦ h₀ (congrArg Subtype.val h)
    ∃ χ : MvPolynomial (Vars n) K⟮x⟯ →ₐ[K⟮x⟯] R,
      (∀ a, χ a = 0 ↔ substitute p q d n K hτ (e.symm (C f)) ∣ a) ∧
      (∀ z : R, ∃ a b, χ b ≠ 0 ∧ χ b * z = χ a) := by
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  let I := Ideal.span {C f}
  let R := Splitting.FibreField (C f)
  let π := Ideal.Quotient.mkₐ K I
  let ψ := (IsScalarTower.toAlgHom K (T[X] ⧸ I) R).comp (π.comp e.toAlgHom)
  have hc (a) : ψ a = residue (C f) (e a) := rfl
  refine generic_point ψ (by rw [hc,he]) h₀ (e.symm (C f)) ?_ ?_
  · intro a
    rw [hc, residue_kernel hf', ← e.apply_symm_apply (C f),e.symm_apply_apply]
    exact _root_.map_dvd_iff e
  · intro z
    obtain ⟨a,b,hb,hz⟩ := IsFractionRing.div_surjective (T[X] ⧸ I) z
    have hn : algebraMap (T[X] ⧸ I) R b ≠ 0 :=
      (map_eq_zero_iff _ (IsFractionRing.injective _ _)).not.mpr (nonZeroDivisors.ne_zero hb)
    obtain ⟨a,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K I).comp e.surjective a
    obtain ⟨b,rfl⟩ := (Ideal.Quotient.mkₐ_surjective K I).comp e.surjective b
    exact ⟨a,b,hn,(mul_comm _ _).trans ((eq_div_iff hn).mp hz.symm)⟩

/-- The maximal algebraic subextension over the marked function on the
generic point of any vertical divisor has degree dividing the w-degree. -/
theorem algebraic_degree {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (f : T) (hf : Prime f) :
    letI : (Ideal.span {C f}).IsPrime :=
      (Ideal.span_singleton_prime (prime_C_iff.mpr hf).ne_zero).mpr (prime_C_iff.mpr hf)
    let R := Splitting.FibreField (C f)
    let x := residue (C f) g
    let F := K⟮x⟯
    Transcendental K x ∧ FiniteDimensional F (algebraicClosure F R) ∧
      Module.finrank F (algebraicClosure F R) ∣ g.natDegree := by
  obtain ⟨_,_,_,_⟩ := coefficient_properties p q d k hp hc hd e
  have hf' := prime_C_iff.mpr hf
  have := (Ideal.span_singleton_prime hf'.ne_zero).mpr hf'
  let L := FractionRing T
  let R := Splitting.FibreField (C f)
  let x := residue (C f) g
  let F := K⟮x⟯
  have hx : Transcendental K x := residue_transcendental hp hc hd e he hg hf
  have hτ : AdjoinSimple.gen K x ≠ 0 := fun h ↦ hx.ne_zero (congrArg Subtype.val h)
  obtain ⟨χ,hk,hfrac⟩ := residue_point e he hf hx.ne_zero
  let φ := (mapAlgHom (IsScalarTower.toAlgHom K T L)).comp e.toAlgHom
  have hφ (a) : φ a = (e a).map (algebraMap T L) := rfl
  have hn : (g.map (algebraMap T L)).natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (IsFractionRing.injective _ _) _
  have : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have H := maximal_degree hτ (show 0 < (g.map (algebraMap T L)).natDegree from hn.symm ▸ hg)
    hf φ (by rw [hφ,he]) (u := e.symm (C f)) (by rw [hφ,e.apply_symm_apply,map_C])
    χ hk hfrac
  rw [hn] at H
  exact ⟨hx,H⟩

end KorasRussell.PolynomialCover.Curves
