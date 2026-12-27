module

public import KorasRussell.Cylinders.Separated.Presentation

/-!
# A finite transverse thickening

Set x=z=0, retain y and the cylinder variable, and take t modulo its
q-th power. This tests transverse order without a formal completion.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

abbrev Jet (R : Type*) [CommRing R] (q : ℕ) := AdjoinRoot (X^q : R[X])

namespace Jet

variable {R : Type*} [CommRing R] {p q : ℕ}

def variableT (R : Type*) [CommRing R] (q : ℕ) : Jet R q := AdjoinRoot.root _

def residue (R : Type*) [CommRing R] (hq : 0 < q) : Jet R q →ₐ[R] R :=
  AdjoinRoot.liftAlgHom _ (AlgHom.id R R) 0 (by rw [eval₂_pow, eval₂_X, zero_pow hq.ne'])

theorem residue_mk (hq : 0 < q) (P : R[X]) :
    residue R hq (AdjoinRoot.mk (X^q) P) = eval 0 P := by
  rw [residue, AdjoinRoot.liftAlgHom_mk]
  rfl

theorem residue_T (hq : 0 < q) : residue R hq (variableT R q) = 0 := by
  rw [variableT, ← AdjoinRoot.mk_X, residue_mk, eval_X]

theorem residue_of (hq : 0 < q) (a : R) :
    residue R hq (AdjoinRoot.of (X^q) a) = a := by
  rw [← AdjoinRoot.mk_C, residue_mk, eval_C]

theorem T_pow : variableT R q ^ q = 0 := by
  rw [variableT, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

theorem T_dvd (hq : 0 < q) {u : Jet R q} (hu : residue R hq u = 0) : variableT R q ∣ u := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective u
  rw [residue_mk, ← coeff_zero_eq_eval_zero] at hu
  exact _root_.map_dvd (AdjoinRoot.mk _) (X_dvd_iff.mpr hu)

variable [IsDomain R] [UniqueFactorizationMonoid R]

theorem regular (hq : 0 < q) {u : Jet R q} (hu : residue R hq u ≠ 0) :
    IsLeftRegular u := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective u
  rw [residue_mk, ← coeff_zero_eq_eval_zero] at hu
  have hc : IsRelPrime (X^q) P :=
    (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr (X_dvd_iff.not.mpr hu)).pow_left
  intro a b hab
  obtain ⟨f,rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨g,rfl⟩ := AdjoinRoot.mk_surjective b
  dsimp only at hab
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ← map_mul, AdjoinRoot.mk_eq_zero] at hab
  rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
  exact hc.dvd_of_dvd_mul_left hab

omit [UniqueFactorizationMonoid R] in
theorem test (hpq : p < q) {u : Jet R q} (hu : (u * variableT R q)^p = 0) :
    residue R (Nat.zero_lt_of_lt hpq) u = 0 := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective u
  rw [variableT, ← AdjoinRoot.mk_X, ← map_mul, ← map_pow, AdjoinRoot.mk_eq_zero,
    mul_pow, mul_comm] at hu
  obtain ⟨Q,hQ⟩ := (pow_dvd_pow X (show p+1 ≤ q from hpq)).trans hu
  rw [pow_succ, mul_assoc] at hQ
  rw [residue_mk, ← coeff_zero_eq_eval_zero, ← X_dvd_iff]
  exact prime_X.dvd_of_dvd_pow (n := p)
    ⟨Q, mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) hQ⟩

end Jet

namespace Presentation

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T] {p q d : ℕ}
variable (M : Presentation k T p q d)

def jetBase : KR k p q d →ₐ[k] Jet k[X][X] q :=
  KR.lift k p q d 0 (AdjoinRoot.of _ (C X)) 0 (Jet.variableT _ q)
    (by rw [zero_pow M.dpos.ne', zero_mul, zero_add, zero_pow M.ppos.ne',
      zero_add, Jet.T_pow, zero_add])

def jet : T[X] →ₐ[k] Jet k[X][X] q :=
  (aevalTower M.jetBase (AdjoinRoot.of _ X)).comp M.change.symm.toAlgHom

theorem jet_x : M.jet M.x = 0 := by
  rw [jet, x, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, M.change.symm_apply_apply, aevalTower_C]
  exact KR.lift_x _ _ _ _ _ _ _ _ _

theorem jet_z : M.jet M.z = 0 := by
  rw [jet, z, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, M.change.symm_apply_apply, aevalTower_C]
  exact KR.lift_z _ _ _ _ _ _ _ _ _

theorem jet_t : M.jet M.t = Jet.variableT _ q := by
  rw [jet, t, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, M.change.symm_apply_apply, aevalTower_C]
  exact KR.lift_t _ _ _ _ _ _ _ _ _

theorem jet_residue (u : T[X]) : Jet.residue _ M.qpos (M.jet u) = M.planeMap u := by
  let ψ := (Jet.residue k[X][X] M.qpos).restrictScalars k
  let φ := PolynomialCover.projectLine k p q d M.ppos M.qpos M.dpos
  have he : ψ.comp M.jetBase = (CAlgHom (R := k)).comp φ := by
    apply KR.hom_ext <;>
      simp only [AlgHom.comp_apply, ψ, AlgHom.restrictScalars_apply, jetBase, φ,
        PolynomialCover.projectLine, KR.lift_x, KR.lift_y, KR.lift_z, KR.lift_t,
        map_zero, CAlgHom_apply, Jet.residue_of, Jet.residue_T]
  have h : ψ.comp (aevalTower M.jetBase (AdjoinRoot.of _ X)) = mapAlgHom φ := by
    apply Polynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      rw [AlgHom.comp_apply, AlgHom.comp_apply, CAlgHom_apply, aevalTower_C, AlgHom.comp_apply,
        coe_mapAlgHom, CAlgHom_apply, map_C]
      exact DFunLike.congr_fun he c
    · rw [AlgHom.comp_apply, aevalTower_X, coe_mapAlgHom, map_X]
      exact Jet.residue_of M.qpos _
  exact DFunLike.congr_fun h (M.change.symm u)

theorem jet_divides {u : T[X]} (h : u ∈ M.locus) : Jet.variableT _ q ∣ M.jet u :=
  Jet.T_dvd M.qpos ((M.jet_residue u).trans ((M.plane_zero u).mpr h))

end Presentation
end KorasRussell.Cylinders.Separated
