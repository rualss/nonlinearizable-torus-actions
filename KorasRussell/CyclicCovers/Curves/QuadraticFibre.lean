module

public import KorasRussell.CyclicCovers.Curves.RootComparison
public import KorasRussell.CyclicCovers.Splitting.PowerResidue
public import KorasRussell.Discriminant.Pencil

/-! # Square roots and the relative closure of the marked field -/

@[expose] public section

noncomputable section

open Polynomial IntermediateField
open KorasRussell.Discriminant
open KorasRussell.PolynomialCover.Splitting

namespace KorasRussell.PolynomialCover.Curves

variable {K R : Type*} [Field K] [Field R] [Algebra K R] {x : R}

theorem square_root_not_in_base (hx : Transcendental K x) {α : K} {z : R}
    (hz : z^2 = x - algebraMap K R α) : z ∉ (⊥ : IntermediateField K⟮x⟯ R) := by
  intro h
  obtain ⟨t,rfl⟩ := mem_bot.mp h
  obtain ⟨a,b,hb,he⟩ := rational_fraction t
  let k := K⟮x⟯
  have H := congrArg k.val he
  rw [map_mul,← aeval_algHom_apply,← aeval_algHom_apply] at H
  change algebraMap k R t * aeval x b = aeval x a at H
  have H' : (X-C α)*b^2 = a^2 := by
    apply transcendental_iff_injective.mp hx
    rw [map_mul,map_sub,aeval_X,aeval_C,map_pow,map_pow,← hz,← mul_pow,H]
  have hb' : b ≠ 0 := fun h ↦ hb (by rw [h,map_zero])
  have hd := congrArg natDegree H'
  rw [natDegree_mul (prime_X_sub_C _).ne_zero (pow_ne_zero _ hb'),
    natDegree_X_sub_C,natDegree_pow,natDegree_pow] at hd
  omega

theorem square_root_generates (hx : Transcendental K x) {α : K} {z : R}
    (hz : z^2 = x - algebraMap K R α)
    (hd : FiniteDimensional K⟮x⟯ (algebraicClosure K⟮x⟯ R))
    (hle : Module.finrank K⟮x⟯ (algebraicClosure K⟮x⟯ R) ≤ 2) :
    algebraicClosure K⟮x⟯ R = (K⟮x⟯)⟮z⟯ ∧
      Module.finrank K⟮x⟯ (algebraicClosure K⟮x⟯ R) = 2 := by
  let k := K⟮x⟯
  have hmem : IsIntegral k z := by
    apply IsIntegral.of_pow zero_lt_two
    rw [hz,← AdjoinSimple.algebraMap_gen K x,IsScalarTower.algebraMap_apply K K⟮x⟯ R,
      ← map_sub]
    exact isIntegral_algebraMap
  have hs : (k : Type _)⟮z⟯ ≤ algebraicClosure k R :=
    adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (mem_algebraicClosure_iff'.mpr hmem))
  have := adjoin.finiteDimensional hmem
  have hn : Module.finrank k k⟮z⟯ ≠ 1 :=
    mt (fun h ↦ (adjoin_simple_eq_bot_iff.mp (finrank_eq_one_iff.mp h)))
      (square_root_not_in_base hx hz)
  have hp := Module.finrank_pos (R := k) (M := k⟮z⟯)
  have hle' : 2 ≤ Module.finrank k k⟮z⟯ := by omega
  have he := (eq_of_le_of_finrank_le hs (hle.trans hle')).symm
  exact ⟨he,le_antisymm hle (he.symm ▸ hle')⟩

variable {T : Type*} [CommRing T] [Algebra K T] {a c b f : T}

theorem square_equivalence (g : T[X]) (hf : Prime f) (α : K) :
    IsSquare (residue (C f) g - algebraMap K (FibreField (C f)) α) ↔
      SquareMod (g - algebraMap K T[X] α) f := by
  have he : residue (C f) g - algebraMap K (FibreField (C f)) α =
      residue (C f) (g - algebraMap K T[X] α) := by
    rw [map_sub]
    rfl
  rw [he,SquareMod,isSquare_iff_exists_sq,isSquare_iff_exists_sq]
  simpa only [eq_comm] using residue_power_iff hf (g - algebraMap K T[X] α) zero_lt_two

theorem primitive_pair [UniqueFactorizationMonoid T] (A c : T) :
    ∃ D A₀ c₀ : T, A = D*A₀ ∧ c = D*c₀ ∧ IsRelPrime A₀ c₀ := by
  let := Classical.choice (inferInstance : Nonempty (NormalizedGCDMonoid T))
  obtain ⟨A₀,c₀,hA,hc,h⟩ := extract_gcd A c
  exact ⟨_,A₀,c₀,hA,hc,fun _ ha hb ↦ isUnit_of_dvd_unit (dvd_gcd ha hb) h⟩

variable [IsAlgClosed K] [CharZero K] {p q d n : ℕ}

theorem discriminant_equivalence (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (e : Base K p q d n ≃ₐ[K] T[X]) (ha : a ≠ 0)
    (he : e (marked K p q d n) = C a * X^2 + C c * X + C b) (hf : Prime f) (α : K) :
    IsSquare (residue (C f) (e (marked K p q d n)) - algebraMap K (FibreField (C f)) α) ↔
      ∃ A D A₀ c₀ : T, a = A^2 ∧ A = D*A₀ ∧ c = D*c₀ ∧ IsRelPrime A₀ c₀ ∧
        Associated f (c₀^2 - 4*A₀^2*(b-algebraMap K T α)) := by
  obtain ⟨_,_,_,_⟩ := coefficient_properties p q d n hp hc hd e
  rw [square_equivalence _ hf]
  have hg : 0 < (e (marked K p q d n)).natDegree := by rw [he,natDegree_quadratic ha]; decide
  constructor
  · intro h
    have H := ((double_splitting p q d n hp hc hd e _ rfl hg α).2.1 f hf h).2
    rw [he,leadingCoeff_quadratic ha,isSquare_iff_exists_sq] at H
    obtain ⟨A,rfl⟩ := H
    have hA : A ≠ 0 := fun h ↦ ha (by rw [h,sq,zero_mul])
    obtain ⟨D,A₀,c₀,hA₀,hc₀,hcop⟩ := primitive_pair A c
    exact ⟨A,D,A₀,c₀,rfl,hA₀,hc₀,hcop,
      (quadratic_splitting p q d n hp hc hd e A c b D A₀ c₀ hA he hA₀ hc₀ hcop α f hf).mp h⟩
  · rintro ⟨A,D,A₀,c₀,rfl,hA₀,hc₀,hcop,h⟩
    have hA : A ≠ 0 := fun h ↦ ha (by rw [h,sq,zero_mul])
    exact (quadratic_splitting p q d n hp hc hd e A c b D A₀ c₀ hA he hA₀ hc₀ hcop α f hf).mpr h

end KorasRussell.PolynomialCover.Curves
