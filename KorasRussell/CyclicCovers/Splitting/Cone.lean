module

public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Module.LinearMap.Rat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.Ring

/-!
# A lattice covered by additive submonoids

Suppose a nonnegative function on a lattice vanishes only at the origin
and is additive on each member of a finite cover by submonoids. Then the
rank of the lattice is strictly smaller than the size of the cover.
The proof extends each additive restriction to a rational linear functional.
-/

@[expose] public section

noncomputable section

namespace KorasRussell.PolynomialCover.Splitting

variable {ι J : Type*}

private def latticeMap (ι : Type*) : (ι → ℤ) →+ (ι → ℚ) where
  toFun z i := z i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

private theorem latticeMap_injective (ι : Type*) : Function.Injective (latticeMap ι) := by
  intro x y he
  ext i
  exact Int.cast_injective (α := ℚ) (congrFun he i)

/-- The graph of differences of a function additive on a submonoid. -/
private def degreeGraph {G : Type*} [AddCommGroup G] (S : AddSubmonoid G)
    (d : G → ℕ) (hd : ∀ a ∈ S, ∀ b ∈ S, d (a + b) = d a + d b) :
    AddSubgroup (G × ℚ) where
  carrier := {x | ∃ a ∈ S, ∃ b ∈ S, x = (a - b, (d a : ℚ) - d b)}
  zero_mem' := ⟨0, S.zero_mem, 0, S.zero_mem, by simp; rfl⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨c, hc, e, he, rfl⟩
    refine ⟨a + c, S.add_mem ha hc, b + e, S.add_mem hb he, ?_⟩
    rw [hd a ha c hc, hd b hb e he, Nat.cast_add, Nat.cast_add]
    apply Prod.ext
    · exact sub_add_sub_comm _ _ _ _
    · exact sub_add_sub_comm _ _ _ _
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, Prod.ext (neg_sub _ _) (neg_sub _ _)⟩

private theorem linear_extension (S : AddSubmonoid (ι → ℤ)) (d : (ι → ℤ) → ℕ)
    (hd : ∀ a ∈ S, ∀ b ∈ S, d (a + b) = d a + d b) :
    ∃ ℓ : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ z ∈ S, ℓ (latticeMap ι z) = d z := by
  let G := degreeGraph S d hd
  let f := (latticeMap ι).comp ((AddMonoidHom.fst _ _).comp G.subtype)
  let g := (AddMonoidHom.snd _ _).comp G.subtype
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, a, ha, b, hb, rfl⟩ h
    have hab : a - b = 0 := latticeMap_injective ι
      ((show latticeMap ι (a-b) = 0 from h).trans (map_zero _).symm)
    apply Subtype.ext
    simp [sub_eq_zero.mp hab]
  obtain ⟨k, hk⟩ := (Module.Baer.of_isDivisibleBy ℚ).extension_property_addMonoidHom f hf g
  refine ⟨k.toRatLinearMap, fun z hz ↦ ?_⟩
  have h0 : d 0 = 0 := by
    have := hd 0 S.zero_mem 0 S.zero_mem
    rw [zero_add] at this
    omega
  have hz' : (z, (d z : ℚ)) ∈ G := ⟨z, hz, 0, S.zero_mem, by simp [h0]⟩
  exact DFunLike.congr_fun hk ⟨_, hz'⟩

private theorem integral_multiple [Fintype ι] (x : ι → ℚ) :
    ∃ (n : ℚ) (z : ι → ℤ), 0 < n ∧ latticeMap ι z = n • x := by
  let m := ∏ i, (x i).den
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Rat.den_ne_zero _)
  have h (i : ι) : (x i).den ∣ m :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose q hq using h
  refine ⟨m, fun i ↦ (q i : ℤ) * (x i).num, Nat.cast_pos.mpr hm, ?_⟩
  ext i
  change (((q i : ℤ) * (x i).num : ℤ) : ℚ) = (m : ℚ) * x i
  rw [Int.cast_mul, Int.cast_natCast, hq i, Nat.cast_mul, mul_comm _ (q i : ℚ), mul_assoc,
    Rat.den_mul_eq_num]

/-- A sharp rank bound for a finite cover by positive additive pieces. -/
theorem rank_lt_of_submonoid_cover [Fintype ι] [Fintype J]
    (S : J → AddSubmonoid (ι → ℤ)) (d : (ι → ℤ) → ℕ)
    (hcover : ∀ z, ∃ j, z ∈ S j)
    (hpos : ∀ z, z ≠ 0 → 0 < d z)
    (hadd : ∀ j, ∀ a ∈ S j, ∀ b ∈ S j, d (a + b) = d a + d b) :
    Fintype.card ι < Fintype.card J := by
  choose ℓ hℓ using fun j ↦ linear_extension (S j) d (hadd j)
  let F : (ι → ℚ) →ₗ[ℚ] (J → ℚ) := LinearMap.pi ℓ
  have hF : ∀ x : ι → ℚ, x ≠ 0 → ∃ j, 0 < F x j := by
    intro x hx
    obtain ⟨n, z, hn, hz⟩ := integral_multiple x
    have hne : z ≠ 0 := by
      intro he
      rw [he, map_zero] at hz
      exact smul_ne_zero hn.ne' hx hz.symm
    obtain ⟨j, hj⟩ := hcover z
    have h : 0 < F (latticeMap ι z) j := by
      change 0 < ℓ j (latticeMap ι z)
      rw [hℓ j z hj]
      exact Nat.cast_pos.mpr (hpos z hne)
    rw [hz, map_smul, Pi.smul_apply, smul_eq_mul] at h
    exact ⟨j, pos_of_mul_pos_right h hn.le⟩
  have hi : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    obtain ⟨j, hj⟩ := hF x hn
    rw [hx] at hj
    exact (lt_irrefl _ hj)
  have hns : ¬ Function.Surjective F := by
    intro hs
    obtain ⟨x, hx⟩ := hs (fun _ ↦ -1)
    by_cases hz : x = 0
    · obtain ⟨j, _⟩ := hcover 0
      rw [hz, map_zero] at hx
      exact zero_ne_one (by simpa using congrFun hx j : (0 : ℚ) = 1)
    obtain ⟨j, hj⟩ := hF x hz
    rw [hx] at hj
    exact (not_lt.mpr (neg_nonpos.mpr zero_le_one)) hj
  rw [← Module.finrank_pi ℚ, ← Module.finrank_pi ℚ]
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hi) fun he ↦ ?_
  exact hns ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi)

end KorasRussell.PolynomialCover.Splitting
