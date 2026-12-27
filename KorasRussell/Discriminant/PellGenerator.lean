module

public import KorasRussell.Discriminant.NormOne

/-! # The norm-one generator from the unique split divisor -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Discriminant

/-- A split prime gives an integral generator modulo scalar units on
the generic curve. Its square divided by its norm generates the
norm-one subgroup modulo signs. -/
theorem pell_generator {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree)
    (α : K) (f : T) (hf : Prime f) :
    let P := g - algebraMap K T[X] α
    SquareMod P f →
    ∃ (M N : T[X]) (c : K) (V : (GenericDouble P)ˣ) (δ : (FractionRing T)ˣ),
      N ≠ 0 ∧ c ≠ 0 ∧ M ^ 2 - P * N ^ 2 = C (algebraMap K T c * f) ∧
      V.val = ⟨M.map (algebraMap T _), N.map (algebraMap T _)⟩ ∧
      δ.val = algebraMap T _ (algebraMap K T c * f) ∧
      (∀ W : (GenericDouble P)ˣ, ∃ (b : (FractionRing T)ˣ) (n : ℤ),
        W = scalarUnit P b * V ^ n) ∧
      ∀ W : (GenericDouble P)ˣ, W.val.norm = 1 ↔
        ∃ n : ℤ, W = (V ^ 2 / scalarUnit P δ) ^ n ∨ W = -(V ^ 2 / scalarUnit P δ) ^ n := by
  intro P hs
  obtain ⟨hdom, hfac, _, _⟩ := coefficient_properties p q d k hp hc hd e
  have : CharZero T := (RingHom.charZero_iff (algebraMap K T).injective).mp inferInstance
  obtain ⟨hdom', hfac', hunit⟩ := double_cover p q d k hp hc hd e he α
  obtain ⟨M,N,c,hN,hc',hsol⟩ :=
    ((double_splitting p q d k hp hc hd e g he hg α).1 f hf).mp hs
  let U : Double P := ⟨M,N⟩
  let t := algebraMap K T c * f
  let ρ := algebraMap T (FractionRing T)
  have ht : Prime t :=
    (associated_unit_mul_right f _ ((isUnit_iff_ne_zero.mpr hc').map (algebraMap K T))).prime hf
  have hU : U.norm = C t := by rw [norm_formula]; exact hsol
  have hn : ρ t ≠ 0 := (map_ne_zero_iff ρ (IsFractionRing.injective _ _)).mpr ht.ne_zero
  have hns : ¬ IsSquare (ρ t) := by
    intro hh
    obtain ⟨r, hr⟩ := (square_of_fraction hh).exists_sq _
    exact not_irreducible_pow (by decide : (2 : ℕ) ≠ 1) (hr ▸ ht.irreducible)
  let δ := Units.mk0 _ hn
  have hv : (genericInclusion P U).norm = C δ.val := by
    rw [genericInclusion_norm, hU, map_C]
    rfl
  have hvu : IsUnit (genericInclusion P U) :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by rw [hv]; exact δ.isUnit.map C)
  have hunit' (a : Double P) (ha : IsUnit a) :
      ∃ s : T, s ≠ 0 ∧ algebraMap T (Double P) s = a := by
    obtain ⟨b,hb,rfl⟩ := hunit a ha
    exact ⟨algebraMap K T b, (map_ne_zero_iff _ (algebraMap K T).injective).mpr hb, rfl⟩
  have hpos : 0 < P.natDegree := by
    unfold P
    rwa [Polynomial.algebraMap_apply, natDegree_sub_C]
  have hgen := generated_by_prime_norm hpos ht hU hunit' hvu.unit hvu.unit_spec
  exact ⟨M,N,c,hvu.unit,δ,hN,hc',hsol,rfl,rfl,hgen,
    norm_one_classification P hvu.unit δ hv hns hgen⟩

end KorasRussell.Discriminant
