module

public import KorasRussell.CyclicCovers.Splitting.UnitDefinitions

/-! # Product coordinates for a group of units modulo scalars -/

@[expose] public section

noncomputable section

namespace KorasRussell.PolynomialCover.Splitting

variable {B ι : Type*} [CommRing B] (L : Type*) [CommRing L] [Algebra L B] [Fintype ι]
    (v : ι → Bˣ)

/-- The map from the scalar unit and the integer exponent vector. -/
def expansion : Lˣ × Multiplicative (ι → ℤ) →* Bˣ where
  toFun p := Units.map (algebraMap L B).toMonoidHom p.1 * ∏ i, v i ^ (p.2.toAdd i)
  map_one' := by
    change Units.map (algebraMap L B).toMonoidHom 1 * ∏ i, v i ^ (0 : ℤ) = 1
    simp
  map_mul' p q := by
    change Units.map (algebraMap L B).toMonoidHom (p.1 * q.1) *
      (∏ i, v i ^ (p.2.toAdd i + q.2.toAdd i)) = _
    simp only [map_mul, zpow_add, Finset.prod_mul_distrib]
    ac_rfl

theorem expansion_scalar (c : Lˣ) :
    (expansion L v (c, 1)).val = algebraMap L B c := by
  change (Units.map (algebraMap L B).toMonoidHom c * ∏ i, v i ^ (0 : ℤ)).val = _
  rw [Finset.prod_eq_one (fun _ _ ↦ zpow_zero _), mul_one]
  rfl

/-- An element can be expressed using the chosen generic units and a
nonzero scalar. -/
def Represented (x : B) : Prop :=
  ∃ p, (expansion L v p).val = x

theorem represented_one : Represented L v 1 := ⟨1, by rw [map_one]; rfl⟩

theorem represented_scalar {c : L} (hc : IsUnit c) :
    Represented L v (algebraMap L B c) :=
  ⟨(hc.unit, 1), expansion_scalar _ _ _⟩

theorem represented_generator (j : ι) : Represented L v (v j).val := by
  classical
  let z : ι → ℤ := fun i ↦ if i = j then 1 else 0
  refine ⟨(1, Multiplicative.ofAdd z), ?_⟩
  change (Units.map (algebraMap L B).toMonoidHom 1 * ∏ i, v i ^ z i).val = _
  rw [map_one, one_mul, Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · simp [z]
  · intro i _ h
    simp [z,h]

variable {L v}

theorem Represented.mul {x y : B} (hx : Represented L v x) (hy : Represented L v y) :
    Represented L v (x * y) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a*b, by rw [map_mul]; rfl⟩

theorem Represented.cancel {x y : B} (h : Represented L v (x * y)) (hy : Represented L v y) :
    Represented L v x := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a / b, ?_⟩
  apply (expansion L v b).isUnit.mul_right_cancel
  rw [← Units.val_mul, ← map_mul, div_mul_cancel, ha]

theorem expansion_injective (hi : Function.Injective (algebraMap L B))
    (hv : IndependentUnits (L := L) v) : Function.Injective (expansion L v) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨c,z⟩ he
  have hc : (Units.map (algebraMap L B).toMonoidHom c) *
      (∏ i, v i ^ z.toAdd i) = 1 := he
  have hz : z.toAdd = 0 := by
    apply hv
    refine ⟨c⁻¹.val, ?_⟩
    rw [eq_inv_of_mul_eq_one_right hc]
    rfl
  have hz' : z = 1 := congrArg Multiplicative.ofAdd hz
  subst z
  refine Prod.ext ?_ rfl
  apply Units.ext
  apply hi
  change algebraMap L B c = algebraMap L B 1
  rw [← expansion_scalar L v c, he, map_one]
  rfl

def exponentEquiv {J : Type*} (e : ι ≃ J) :
    Multiplicative (J → ℤ) ≃* Multiplicative (ι → ℤ) where
  toFun z := Multiplicative.ofAdd (z.toAdd ∘ e)
  invFun z := Multiplicative.ofAdd (z.toAdd ∘ e.symm)
  left_inv z := congrArg Multiplicative.ofAdd (show (z.toAdd ∘ e) ∘ e.symm = z.toAdd from
    funext fun _ ↦ by simp)
  right_inv z := congrArg Multiplicative.ofAdd (show (z.toAdd ∘ e.symm) ∘ e = z.toAdd from
    funext fun _ ↦ by simp)
  map_mul' _ _ := rfl

theorem unit_coordinates {n : ℕ} (hcard : Fintype.card ι = n)
    (hi : Function.Injective (algebraMap L B)) (hv : IndependentUnits (L := L) v)
    (hgen : ∀ a : Bˣ, Represented L v a.val) :
    ∃ φ : (Lˣ × Multiplicative (Fin n → ℤ)) ≃* Bˣ,
      ∀ c : Lˣ, (φ (c, 1)).val = algebraMap L B c := by
  have hs : Function.Surjective (expansion L v) := by
    intro a
    obtain ⟨p,hp⟩ := hgen a
    exact ⟨p, Units.ext hp⟩
  let e := MulEquiv.ofBijective (expansion L v) ⟨expansion_injective hi hv, hs⟩
  let f := exponentEquiv (Fintype.equivFinOfCardEq hcard)
  exact ⟨((MulEquiv.refl Lˣ).prodCongr f).trans e, fun c ↦ expansion_scalar L v c⟩

end KorasRussell.PolynomialCover.Splitting
