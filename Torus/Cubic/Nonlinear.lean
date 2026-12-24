module

public import Torus.Cubic.Fixed

/-! # The tangent space to the fixed locus

In a linearizing chart the fixed functor would be isomorphic to its
tangent space at the origin of the cubic. We only need linearity of the
involution changing the signs of the extra coordinates.
-/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open TrivSqZeroExt DualNumber
open Double (offset offset_apply offset_residue offset_eta offset_snd residue dualMap)

variable {d : ℕ} {R S : Type} [CommRing R] [CommRing S]

def infinitesimal (v : Fin 4 → R) : Point R[ε] :=
  ⟨inr (v 0), 0, inr (v 2), inr (v 3), inr (v 1), by
    rw [pow_succ,sq,inr_mul_inr,zero_mul,branch,mul_pow,mul_pow,sq,inr_mul_inr,
      zero_mul,zero_mul,add_zero]⟩

def readTangent (p : Point R[ε]) := ![p.x.snd,p.t.snd,p.z.snd,p.u.snd]

theorem read_inf (v : Fin 4 → R) : readTangent (infinitesimal v) = v := by
  funext i; fin_cases i <;> rfl

variable [Algebra ℂ R] [Algebra ℂ S]

theorem from_zero {p : Point R[ε]} (hp : p.map (residue R) = origin R) :
    infinitesimal (readTangent p) = p := by
  have H (z : R[ε]) (h : z.fst = 0) : inr z.snd = z := TrivSqZeroExt.ext h.symm rfl
  have hx : p.x.fst = 0 := congrArg Point.x hp
  have hz : p.z.fst = 0 := congrArg Point.z hp
  have ht : p.t.fst = 0 := congrArg Point.t hp
  have hu : p.u.fst = 0 := congrArg Point.u hp
  have hy : 0 = p.y := by
    have he := p.eqn
    rw [branch,← H _ ht,← H _ hx,pow_succ,sq,inr_mul_inr,zero_mul,
      mul_pow,mul_pow,sq,inr_mul_inr,zero_mul,zero_mul,add_zero] at he
    exact he
  exact Point.ext (H _ hx) hy (H _ hz) (H _ hu) (H _ ht)

theorem map_inf (φ : R →ₐ[ℂ] S) (v : Fin 4 → R) :
    (infinitesimal v).map (dualMap φ) = infinitesimal (φ ∘ v) := by
  have h (x : R) : dualMap φ (inr x) = inr (φ x) := by
    change (φ 0,φ x) = (0,φ x)
    rw [map_zero]
  apply Point.ext <;> first | exact h _ | exact map_zero _

namespace Chart

variable (J : Chart d)

def sign (q : Space d R) : Space d R := (q.1,-q.2)

def SignLinear : Prop := ∀ {R : Type} [CommRing R] [Algebra ℂ R],
  ∃ L : Aff d R →ₗ[R] Aff d R, ∀ q, J.app (sign q) = L (J.app q)

def shift (p : Point R) (q : Point R) : Space d R[ε] :=
  J.app.symm (offset (J.app (p,0)) (J.app (q,0)))

def unshift (w : Point R[ε]) : Space d R := J.app.symm (affMap snd (J.app (w,0)))

variable (h : J.SignLinear)
include h

theorem shift_fixed (p q : Point R) : (J.shift p q).2 = 0 := by
  obtain ⟨L,hL⟩ := h (R := R[ε])
  have H (p : Point R) :
      L (affMap (inlAlgHom ℂ R R) (J.app (p,0))) = affMap (inlAlgHom ℂ R R) (J.app (p,0)) := by
    rw [J.natural,← hL]
    apply congrArg J.app
    refine Prod.ext rfl ?_
    funext i
    simp [sign,spaceMap]
  apply neg_fixed
  apply congrArg Prod.snd (show sign (J.shift p q) = J.shift p q from ?_)
  apply J.app.injective
  rw [hL,shift,Equiv.apply_symm_apply,offset,map_add,map_smul,H,H]

theorem unshift_fixed (w : Point R[ε]) : (J.unshift w).2 = 0 := by
  let p := (w.map (residue R))
  let v := J.unshift w
  have hp : affMap (residue R) (J.app (w,0)) = J.app (p,0) := by
    rw [J.natural]
    exact congrArg J.app (Prod.ext rfl (funext fun _ => map_zero _))
  have he : J.app (w,0) = offset (J.app (p,0)) (J.app v) := by
    rw [← hp,show J.app v = _ from J.app.apply_symm_apply _,offset_eta]
  obtain ⟨L,hL⟩ := h (R := R[ε])
  let i := inlAlgHom ℂ R R
  have H (q : Space d R) : L (affMap i (J.app q)) = affMap i (J.app (sign q)) := by
    rw [J.natural,← hL,J.natural]
    apply congrArg J.app
    refine Prod.ext rfl ?_
    funext k
    exact (map_neg i _).symm
  have hs : J.app (w,0) = offset (J.app (p,0)) (J.app (sign v)) := by
    have he' := hL (w,0)
    rw [show sign (w,(0:Fin d → R[ε])) = (w,0) by simp [sign],he,offset,map_add,map_smul] at he'
    change _ = L (affMap i _) + _ • L (affMap i _) at he'
    rw [H,H,show sign (p,(0:Fin d → R)) = (p,0) by simp [sign]] at he'
    exact he.trans he'
  have hv := congrArg (affMap snd) (hs.symm.trans he)
  rw [offset_snd,offset_snd] at hv
  exact neg_fixed (congrArg Prod.snd (J.app.injective hv))

omit h in
theorem shift_origin (q : Point R) :
    (J.shift (origin R) q).1.map (residue R) = origin R := by
  have he : spaceMap (residue R) (J.shift (origin R) q) = (origin R,0) := by
    apply J.app.injective
    rw [← J.natural,shift,Equiv.apply_symm_apply,offset_residue]
  exact congrArg Prod.fst he

def tangent (h : J.SignLinear) : Point R ≃ (Fin 4 → R) where
  toFun q := readTangent (J.shift (origin R) q).1
  invFun v := (J.unshift (infinitesimal v)).1
  left_inv q := by
    dsimp only
    rw [from_zero (J.shift_origin q),unshift,← J.shift_fixed h (origin R) q,
      Prod.mk.eta,shift,Equiv.apply_symm_apply,offset_snd,Equiv.symm_apply_apply]
  right_inv v := by
    dsimp only
    have hp : J.app (origin R,0) =
        affMap (residue R) (J.app (infinitesimal v,0)) := by
      rw [J.natural]
      exact congrArg J.app (Prod.ext rfl (funext fun _ => (map_zero _).symm))
    rw [shift,hp,show ((J.unshift (infinitesimal v)).1,(0 : Fin d → R)) = J.unshift (infinitesimal v) from Prod.ext rfl (J.unshift_fixed h _).symm,unshift,
      Equiv.apply_symm_apply,offset_eta,Equiv.symm_apply_apply]
    exact read_inf _

theorem tangent_natural (φ : R →ₐ[ℂ] S) (p : Point R) :
    φ ∘ J.tangent h p = J.tangent h (p.map φ) := by
  have H (q : Point R) : affMap φ (J.app (q,0)) = J.app (q.map φ,0) := by
    rw [J.natural]
    exact congrArg J.app (Prod.ext rfl (funext fun _ => map_zero φ))
  have he : spaceMap (dualMap φ) (J.shift (origin R) p) = J.shift (origin S) (p.map φ) := by
    apply J.app.injective
    rw [← J.natural,shift,shift,Equiv.apply_symm_apply,Equiv.apply_symm_apply,
      ← H,show origin S = (origin R).map φ by ext <;> simp [origin,Point.map],← H,
      offset_apply,offset_apply]
    rfl
  have hv := congrArg Prod.fst he
  apply Function.LeftInverse.injective read_inf
  rw [← map_inf]
  dsimp only [tangent,Equiv.coe_fn_mk]
  rw [from_zero (J.shift_origin p),from_zero (J.shift_origin _)]
  exact hv

end Chart

theorem nonlinear (c : Chart d) : ¬ (action c).Linearizable := by
  rintro ⟨J,hJ⟩
  let K : Chart d := ⟨fun {_} _ _ => c.app.trans J.app,fun f p => by
    simp only [Equiv.trans_apply,J.natural,c.natural]⟩
  have h : K.SignLinear := by
    intro R _ _
    let g : GroupT d R := (1,fun _ => -1)
    obtain ⟨L,hL⟩ := hJ g
    refine ⟨L,fun q => ?_⟩
    have he : act g q = Chart.sign q := by
      apply Prod.ext (scale_one _)
      funext i; simp [act,g,Chart.sign]
    simpa only [K,Equiv.trans_apply,act_chart,he] using hL (c.app q)
  exact no_four ⟨⟨K.tangent h,K.tangent_natural h⟩⟩

end Torus.Cubic
