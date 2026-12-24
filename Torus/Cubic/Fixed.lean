module

public import Torus.Cubic.Action

/-! # The subtorus of the last d factors and its fixed functor -/

@[expose] public section
noncomputable section
namespace Torus

variable {d : ℕ} {R S : Type} [CommRing R] [CommRing S]

namespace Action
variable (A : Action d)

/-- The closed fixed locus of the split subtorus g ↦ (1,g). -/
def TailFixed (R : Type) [CommRing R] [Algebra ℂ R] :=
  {p : Aff d R // ∀ g : Fin d → Rˣ, A.act (1,g) p = p}

/-- Naturality is expressed in the ambient affine space, by inclusion. -/
structure TailFour where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R], A.TailFixed R ≃ (Fin 4 → R)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (p : A.TailFixed R) (q : A.TailFixed S),
    affMap φ p.val = q.val → φ ∘ app p = app q

structure TailCylinder where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R],
    A.TailFixed R × R ≃ (Fin 4 → R) × R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (p : A.TailFixed R) (q : A.TailFixed S) (r : R),
    affMap φ p.val = q.val →
    (φ ∘ (app (p,r)).1,φ (app (p,r)).2) = app (q,φ r)

end Action

namespace Cubic
variable (c : Chart d)

def testPoint (d : ℕ) (R : Type) [CommRing R] : Space d R :=
  (⟨1,1,0,0,1,by simp [branch,vv,pp]⟩,1)

def openFn (p : Space d R) : R := p.1.x * p.1.t * ∏ i, p.2 i

theorem recover_unit {a b : Rˣ}
    (hx : χ a 21 = χ b 21) (ht : χ a 50 = χ b 50) : a = b := by
  have hp : a^(21:ℤ) = b^(21:ℤ) := Units.ext hx
  have hq : a^(50:ℤ) = b^(50:ℤ) := Units.ext ht
  have id (v : Rˣ) : (v^(21:ℤ))^(-19:ℤ) * (v^(50:ℤ))^(8:ℤ) = v := by
    rw [← zpow_mul,← zpow_mul,← zpow_add,show (21:ℤ)*(-19)+50*8 = 1 by decide,zpow_one]
  exact (id a).symm.trans (by rw [hp,hq,id])

theorem free (p : Space d R) (hu : IsUnit (openFn p)) :
    Function.Injective (fun g => act g p) := by
  rw [openFn, IsUnit.mul_iff, IsUnit.mul_iff, IsUnit.prod_iff] at hu
  intro g h eq
  apply Prod.ext
  · apply recover_unit
    · exact hu.1.1.mul_right_cancel (congrArg (fun q => q.1.x) eq)
    · exact hu.1.2.mul_right_cancel (congrArg (fun q => q.1.t) eq)
  · funext i
    exact Units.ext ((hu.2 i (Finset.mem_univ _)).mul_right_cancel
      (congrArg (fun q => q.2 i) eq))

variable [Algebra ℂ R] [Algebra ℂ S]

theorem generically_free : (action c).GenericallyFree := by
  refine ⟨fun {_} _ _ q => openFn (c.app.symm q), ?_, ?_, ?_⟩
  · intro R S _ _ _ _ f q
    dsimp only
    rw [← unchart_map, openFn, openFn, map_mul, map_mul, map_prod]
    rfl
  · exact ⟨c.app (testPoint d ℂ), by simp [openFn,testPoint]⟩
  · intro R _ _ q hu g h heq
    exact free _ hu (c.app.injective heq)

theorem effective : (action c).Effective := by
  intro R _ _ g h
  let p := testPoint d R
  apply free p (by simp [p,openFn,testPoint])
  apply c.app.injective
  rw [← act_chart, ← act_chart, h, Action.identity]

theorem fixed : ∃! q, (action c).Fixed q := by
  refine ⟨c.app (zeroPoint d ℂ), ?_, ?_⟩
  · intro g
    rw [act_chart]
    apply congrArg c.app
    apply Prod.ext
    · apply Point.ext <;> simp [zeroPoint,origin,act,scale]
    · funext i; simp [zeroPoint,act]
  · intro q hq
    obtain ⟨p,rfl⟩ := c.app.surjective q
    let g : GroupT d ℂ := (twoUnit, fun _ => twoUnit)
    have h := hq g
    rw [act_chart, Equiv.apply_eq_iff_eq] at h
    apply congrArg c.app
    apply Prod.ext
    · apply Point.ext
      · exact fixed_zero (w := 21) (by decide) (congrArg (fun q => q.1.x) h)
      · exact fixed_zero (w := 150) (by decide) (congrArg (fun q => q.1.y) h)
      · exact fixed_zero (w := -33) (by decide) (congrArg (fun q => q.1.z) h)
      · exact fixed_zero (w := -249) (by decide) (congrArg (fun q => q.1.u) h)
      · exact fixed_zero (w := 50) (by decide) (congrArg (fun q => q.1.t) h)
    · funext i
      exact fixed_zero (w := 1) (by decide) (by
        rw [χ,zpow_one]
        exact congrArg (fun q => q.2 i) h)

theorem neg_fixed {v : Fin d → R} (h : -v = v) : v = 0 := by
  have hh : (2:ℂ) • v = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, h]
  exact (smul_right_injective (Fin d → R) (two_ne_zero : (2:ℂ) ≠ 0))
    (hh.trans (smul_zero _).symm)

theorem fixed_iff (p : Space d R) :
    (∀ g : Fin d → Rˣ, (action c).act (1,g) (c.app p) = c.app p) ↔ p.2 = 0 := by
  simp only [act_chart,Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    apply neg_fixed
    have H := congrArg Prod.snd (h (fun _ => -1))
    simpa [act,funext_iff] using H
  · intro h g
    apply Prod.ext (scale_one _)
    funext i
    simp [act,h]

def slice : Point R ≃ (action c).TailFixed R where
  toFun p := ⟨c.app (p,0),(fixed_iff c _).mpr rfl⟩
  invFun q := (c.app.symm q.val).1
  left_inv p := by simp
  right_inv q := by
    apply Subtype.ext
    have hz : (c.app.symm q.val).2 = 0 := (fixed_iff c _).mp (by
      rw [Equiv.apply_symm_apply]; exact q.property)
    change c.app ((c.app.symm q.val).1,0) = q.val
    rw [← Equiv.eq_symm_apply]
    exact Prod.ext rfl hz.symm

theorem slice_map (φ : R →ₐ[ℂ] S) (p : Point R) :
    affMap φ (slice c p).val = (slice c (p.map φ)).val := by
  change affMap φ (c.app (p,0)) = c.app (p.map φ,0)
  rw [c.natural]
  exact congrArg c.app (Prod.ext rfl (funext fun _ => map_zero φ))

theorem fixed_not_four : ¬ Nonempty (action c).TailFour := by
  rintro ⟨J⟩
  apply no_four
  exact ⟨⟨(slice c).trans J.app,fun φ p => J.natural φ _ _ (slice_map c φ p)⟩⟩

theorem fixed_cylinder : Nonempty (action c).TailCylinder := by
  obtain ⟨J⟩ := cylinder
  refine ⟨⟨fun {_} _ _ => ((slice c).symm.prodCongr (Equiv.refl _)).trans J.app,?_⟩⟩
  intro R S _ _ _ _ φ p q r h
  obtain ⟨p,rfl⟩ := (slice c).surjective p
  have hq : slice c (p.map φ) = q := Subtype.ext ((slice_map c φ p).symm.trans h)
  rw [← hq]
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
  exact J.natural φ (p,r)

end Cubic
end Torus
