module

public import KorasRussell.CyclicCovers.Curves.NormTransport

/-!
# The free algebra obtained by setting the marked parameter equal to g(w)

The ordinary coordinate w is integral of degree n after extension of the
coefficient ring to its fraction field. The Galois action on the other
tensor factor fixes w and commutes with the relative norm.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial

namespace KorasRussell.PolynomialCover.Curves

variable {K Ω L : Type*} [Field K] [Field Ω] [Field L] [Algebra K Ω] [Algebra K L]

def left (K L : Type*) [Field K] [Field L] [Algebra K Ω] [Algebra K L] :
    Ω →ₐ[K] Ω ⊗[K] L := Algebra.TensorProduct.includeLeft

def right (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω] [Algebra K L] :
    L →ₐ[K] Ω ⊗[K] L := Algebra.TensorProduct.includeRight

theorem left_apply (a : Ω) : left K L a = a ⊗ₜ[K] (1 : L) := rfl
theorem right_apply (b : L) : right K Ω b = (1 : Ω) ⊗ₜ[K] b := rfl

/-- Monic normalisation of g(w)−τ. -/
def curveEquation (K : Type*) [Field K] [Algebra K Ω] [Algebra K L] (g : L[X]) (τ : Ω) :
    (Ω ⊗[K] L)[X] :=
  C (right K Ω g.leadingCoeff⁻¹) * (g.map (right K Ω).toRingHom - C (left K L τ))

abbrev Curve (K : Type*) [Field K] [Algebra K Ω] [Algebra K L] (g : L[X]) (τ : Ω) :=
  AdjoinRoot (curveEquation K g τ)

variable {g : L[X]} {τ : Ω}

theorem right_leading_unit (hg : 0 < g.natDegree) :
    IsUnit (right K Ω g.leadingCoeff⁻¹) :=
  (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr
    (ne_zero_of_natDegree_gt hg)))).map _

theorem curveEquation_degree (hg : 0 < g.natDegree) :
    (curveEquation K g τ).natDegree = g.natDegree := by
  rw [curveEquation, natDegree_C_mul_of_isUnit (right_leading_unit hg), natDegree_sub_C,
    natDegree_map]

theorem curveEquation_monic (hg : 0 < g.natDegree) : (curveEquation K g τ).Monic := by
  have hn := ne_zero_of_natDegree_gt hg
  have hr : Function.Injective (right K Ω : L →ₐ[K] Ω ⊗[K] L).toRingHom := RingHom.injective _
  rw [Monic, curveEquation, leadingCoeff_C_mul_of_isUnit (right_leading_unit hg),
    leadingCoeff_sub_of_degree_lt, leadingCoeff_map_of_injective hr]
  · change right K Ω g.leadingCoeff⁻¹ * right K Ω g.leadingCoeff = 1
    rw [← map_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hn),map_one]
  · refine degree_C_le.trans_lt ?_
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (by rw [natDegree_map]; exact hg)),
      natDegree_map]
    exact_mod_cast hg

theorem curve_rank (hg : 0 < g.natDegree) :
    Module.finrank (Ω ⊗[K] L) (Curve K g τ) = g.natDegree := by
  rw [(AdjoinRoot.powerBasis' (curveEquation_monic hg)).finrank,
    AdjoinRoot.powerBasis'_dim,curveEquation_degree hg]

def curveRight (K : Type*) [Field K] [Algebra K Ω] [Algebra K L] (g : L[X]) (τ : Ω) :
    L[X] →ₐ[K] Curve K g τ :=
  ((AdjoinRoot.mkₐ _).restrictScalars K).comp (mapAlgHom (right K Ω))

def curveLeft (K : Type*) [Field K] [Algebra K Ω] [Algebra K L] (g : L[X]) (τ : Ω) :
    Ω →ₐ[K] Curve K g τ :=
  (AdjoinRoot.ofAlgHom K _).comp (left K L)

theorem curveLeft_apply (x : Ω) :
    curveLeft K g τ x = AdjoinRoot.of _ (x ⊗ₜ[K] (1 : L)) := rfl

theorem curveRight_apply (p : L[X]) :
    curveRight K g τ p = AdjoinRoot.mk _ (p.map (right K Ω).toRingHom) := rfl

theorem curveRight_C (c : L) :
    curveRight K g τ (C c) = AdjoinRoot.of _ ((1 : Ω) ⊗ₜ[K] c) := by
  rw [curveRight_apply, map_C,AdjoinRoot.mk_C]
  rfl

theorem curveRight_X : curveRight K g τ X = AdjoinRoot.root _ := by
  rw [curveRight_apply,map_X,AdjoinRoot.mk_X]

theorem curveRight_eq (hg : 0 < g.natDegree) :
    curveRight K g τ g = curveLeft K g τ τ := by
  have H := AdjoinRoot.mk_self (f := curveEquation K g τ)
  have he : AdjoinRoot.mk (curveEquation K g τ)
      (g.map (right K Ω).toRingHom - C (left K L τ)) = 0 := by
    have hu : IsUnit (C (right K Ω g.leadingCoeff⁻¹)) :=
      (right_leading_unit hg).map C
    have h := hu.map (AdjoinRoot.mk (curveEquation K g τ))
    change AdjoinRoot.mk _ (C (right K Ω g.leadingCoeff⁻¹) *
      (g.map (right K Ω).toRingHom - C (left K L τ))) = 0 at H
    rw [map_mul] at H
    apply h.mul_right_inj.mp
    rwa [mul_zero]
  rw [_root_.map_sub,AdjoinRoot.mk_C,sub_eq_zero] at he
  exact he

variable {k : Type*} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
  (e : Ω ≃ₐ[k] Ω)

theorem right_fixed (b : L) : scalarAction K L e (right K Ω b) = right K Ω b := by
  rw [right_apply,scalarAction_apply,map_one]

theorem curveEquation_fixed (hτ : e τ = τ) :
    (curveEquation K g τ).map (scalarAction K L e).toRingEquiv.toRingHom =
      curveEquation K g τ := by
  let ψ := (scalarAction K L e).toRingEquiv.toRingHom
  have hl : ψ (left K L τ) = left K L τ := by
    change scalarAction K L e (left K L τ) = _
    rw [left_apply, scalarAction_apply, hτ]
  have hr (b : L) : ψ (right K Ω b) = right K Ω b := right_fixed e b
  have hcomp : ψ.comp (right K Ω).toRingHom = (right K Ω).toRingHom := RingHom.ext hr
  rw [curveEquation, Polynomial.map_mul, map_C, Polynomial.map_sub,map_map,map_C,hl,hr,hcomp]

def curveAction (K : Type*) [Field K] [Algebra K k] [Algebra K Ω] [Algebra K L]
    [IsScalarTower K k Ω] (g : L[X]) (hτ : e τ = τ) : Curve K g τ ≃+* Curve K g τ :=
  AdjoinRoot.mapRingEquiv (scalarAction K L e).toRingEquiv _ _
    (Associated.of_eq (curveEquation_fixed (K := K) (g := g) e hτ))

theorem curveAction_base (hτ : e τ = τ) (b : Ω ⊗[K] L) :
    curveAction e K g hτ (AdjoinRoot.of _ b) =
      AdjoinRoot.of _ (scalarAction K L e b) := by
  rw [curveAction,AdjoinRoot.coe_mapRingEquiv,AdjoinRoot.map_of]
  rfl

theorem curveAction_right (hτ : e τ = τ) (b : L[X]) :
    curveAction e K g hτ (curveRight K g τ b) = curveRight K g τ b := by
  induction b using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_mul,_root_.map_pow,_root_.map_pow,
      curveRight_C,curveRight_X,curveAction_base,scalarAction_apply,map_one,
      curveAction,AdjoinRoot.coe_mapRingEquiv,AdjoinRoot.map_root]

theorem curveAction_left (hτ : e τ = τ) (a : Ω) :
    curveAction e K g hτ (curveLeft K g τ a) = curveLeft K g τ (e a) := by
  rw [curveLeft_apply,curveAction_base,scalarAction_apply,curveLeft_apply]

variable {ι : Type*}

def positions (K : Type*) [Field K] [Algebra K Ω] [Algebra K L]
    (g : L[X]) (τ : Ω) (Y : ι → L[X]) : MvPolynomial ι Ω →ₐ[K] Curve K g τ :=
  MvPolynomial.aevalTower (curveLeft K g τ) (curveRight K g τ ∘ Y)

theorem positions_equivariant (hτ : e τ = τ) (Y : ι → L[X]) (P : MvPolynomial ι Ω) :
    positions K g τ Y (MvPolynomial.map e.toRingEquiv.toRingHom P) =
      curveAction e K g hτ (positions K g τ Y P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [positions,MvPolynomial.map_C,MvPolynomial.aevalTower_C,MvPolynomial.aevalTower_C,
      curveAction_left]
    rfl
  | add P Q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X P i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,MvPolynomial.map_X,positions,
      MvPolynomial.aevalTower_X,Function.comp_apply,curveAction_right]

def normMap (K : Type*) [Field K] [Algebra K Ω] [Algebra K L]
    (g : L[X]) (τ : Ω) (Y : ι → L[X]) : MvPolynomial ι Ω →* Ω ⊗[K] L :=
  (Algebra.norm (Ω ⊗[K] L)).comp (positions K g τ Y).toRingHom.toMonoidHom

theorem normMap_equivariant (hτ : e τ = τ) (Y : ι → L[X]) (P : MvPolynomial ι Ω) :
    normMap K g τ Y (MvPolynomial.map e.toRingEquiv.toRingHom P) =
      scalarAction K L e (normMap K g τ Y P) := by
  let ψ := (scalarAction K L e).toRingEquiv
  let φ := curveAction e K g hτ
  have he : (algebraMap (Ω ⊗[K] L) (Curve K g τ)).comp ψ.toRingHom =
      φ.toRingHom.comp (algebraMap (Ω ⊗[K] L) (Curve K g τ)) :=
    RingHom.ext fun b ↦ (curveAction_base (g := g) e hτ b).symm
  have H := Algebra.norm_eq_of_equiv_equiv ψ φ he (positions K g τ Y P)
  change Algebra.norm _ (positions K g τ Y _) = ψ (Algebra.norm _ (positions K g τ Y P))
  rw [positions_equivariant e hτ,H, RingEquiv.apply_symm_apply]

end KorasRussell.PolynomialCover.Curves
