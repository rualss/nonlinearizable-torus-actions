module

public import Torus.Action
public import Mathlib.Algebra.DualNumber

/-!
# Tangent representation at the origin

Use dual numbers over every test algebra. An alleged linearization J
identifies the variety with its tangent space by sending q to the tangent
vector represented by J⁻¹(J(0) + ε J(q)). This argument also treats
linearizations that move the origin.
-/

@[expose] public section

noncomputable section
namespace Torus.Double

open TrivSqZeroExt DualNumber
variable {e d : ℕ} {R S : Type} [CommRing R] [CommRing S]

def zeroPoint (e d : ℕ) (R : Type) [CommRing R] : Model e d R := (origin e R, 0)

def infinitesimal (e : ℕ) (v : Aff d R) : Model e d R[ε] :=
  (⟨inr (v.1 0), 0, inr (v.1 2), inr (v.1 3), inr (v.1 1), by
    rw [sq, inr_mul_inr, branch, zero_pow (by decide : 2 ≠ 0), zero_mul,
      add_zero, zero_add, ← mul_assoc, ← pow_succ']
    rw [pow_succ, mul_assoc, inr_mul_inr, mul_zero]⟩,
    fun i => inr (v.2 i))

def readTangent (p : Model e d R[ε]) : Aff d R :=
  (![p.1.x.snd,p.1.t.snd,p.1.z.snd,p.1.u.snd],snd ∘ p.2)

theorem read_inf (v : Aff d R) : readTangent (infinitesimal e v) = v := by
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · rfl

variable [Algebra ℂ R] [Algebra ℂ S]

def residue (R : Type) [CommRing R] [Algebra ℂ R] := fstHom ℂ R R

theorem inf_zero (v : Aff d R) :
    modelMap (residue R) (infinitesimal e v) = zeroPoint e d R := rfl

theorem from_zero {p : Model e d R[ε]} (hp : modelMap (residue R) p = zeroPoint e d R) :
    infinitesimal e (readTangent p) = p := by
  have H (z : R[ε]) (h : z.fst = 0) : inr z.snd = z := TrivSqZeroExt.ext h.symm rfl
  have hx : p.1.x.fst = 0 := congrArg (fun q => q.1.x) hp
  have hy : p.1.y.fst = 0 := congrArg (fun q => q.1.y) hp
  have hz : p.1.z.fst = 0 := congrArg (fun q => q.1.z) hp
  have ht : p.1.t.fst = 0 := congrArg (fun q => q.1.t) hp
  have hu : p.1.u.fst = 0 := congrArg (fun q => q.1.u) hp
  have hy' : 0 = p.1.y := by
    have he := p.1.eqn
    rw [branch, ← H _ ht, ← H _ hx, ← H _ hz, ← H _ hy, sq, sq, inr_mul_inr,
      inr_mul_inr, zero_mul, add_zero, ← mul_assoc, ← pow_succ', pow_succ, mul_assoc,
      inr_mul_inr, mul_zero, add_zero, H _ hy] at he
    exact he
  exact Prod.ext (Double.ext (H _ hx) hy' (H _ hz) (H _ hu) (H _ ht))
    (funext fun i => H _ (congrArg (fun q => q.2 i) hp))

def dualMap (f : R →ₐ[ℂ] S) : R[ε] →ₐ[ℂ] S[ε] where
  toFun z := (f z.fst,f z.snd)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl
  map_mul' x y := by apply TrivSqZeroExt.ext <;> simp <;> rfl
  commutes' c := by
    change (f (algebraMap ℂ R c),f 0) = (algebraMap ℂ S c,(0:S))
    rw [AlgHom.commutes,map_zero]

theorem model_zero (f : R →ₐ[ℂ] S) :
    modelMap f (zeroPoint e d R) = zeroPoint e d S := by
  apply Prod.ext
  · apply Double.ext <;> simp [zeroPoint,modelMap,map,origin]
  · funext i; exact map_zero f

theorem map_inf (f : R →ₐ[ℂ] S) (v : Aff d R) :
    modelMap (dualMap f) (infinitesimal e v) = infinitesimal e (affMap f v) := by
  have h (x : R) : dualMap f (inr x) = inr (f x) := by
    change (f 0,f x) = (0,f x)
    rw [map_zero]
  apply Prod.ext
  · apply Double.ext <;> first | exact h _ | exact map_zero _
  · funext i; exact h _

def offset (p q : Aff d R) : Aff d R[ε] :=
  affMap (inlAlgHom ℂ R R) p + (ε : R[ε]) • affMap (inlAlgHom ℂ R R) q

theorem offset_apply (p q : Aff d R) :
    offset p q = ((fun i => (p.1 i,q.1 i)),fun i => (p.2 i,q.2 i)) := by
  have h (x y : R) : (inl x + (ε:R[ε])*inl y : R[ε]) = (x,y) := by
    apply TrivSqZeroExt.ext <;> simp
  exact Prod.ext (funext fun _ => h _ _) (funext fun _ => h _ _)

theorem offset_residue (p q : Aff d R) : affMap (residue R) (offset p q) = p := by
  rw [offset_apply]; rfl

theorem offset_snd (p q : Aff d R) : affMap snd (offset p q) = q := by
  rw [offset_apply]; rfl

theorem offset_eta (p : Aff d R[ε]) :
    offset (affMap (residue R) p) (affMap snd p) = p := by
  rw [offset_apply]; rfl

/-- A natural linearizing chart on the hypersurface times d lines. -/
structure LinearChart (e d : ℕ) where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Model e d R ≃ Aff d R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (q : Model e d R), affMap f (app q) = app (modelMap f q)
  linear : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : GroupT d R),
    ∃ L : Aff d R →ₗ[R] Aff d R, ∀ q, app (act g q) = L (app q)

theorem linearChart_of_linearizable (c : Jet.Chart (e+1)) (h : (action c d).Linearizable) :
    Nonempty (LinearChart e d) := by
  obtain ⟨J,hJ⟩ := h
  refine ⟨⟨fun {_} _ _ => (chart c).trans J.app, ?_, ?_⟩⟩
  · intro R S _ _ _ _ f q
    simp only [Equiv.trans_apply, J.natural, chart_map]
  · intro R _ _ g
    obtain ⟨L,hL⟩ := hJ g
    exact ⟨L,fun q => by simpa only [act_chart,Equiv.trans_apply] using hL (chart c q)⟩

namespace LinearChart
variable (J : LinearChart e d)

def tangentPoint (q : Model e d R) : Model e d R[ε] :=
  J.app.symm (offset (J.app (zeroPoint e d R)) (J.app q))

theorem tangent_zero (q : Model e d R) :
    modelMap (residue R) (J.tangentPoint q) = zeroPoint e d R := by
  apply J.app.injective
  rw [← J.natural, tangentPoint, Equiv.apply_symm_apply, offset_residue]

def tangent : Model e d R ≃ Aff d R where
  toFun q := readTangent (J.tangentPoint q)
  invFun v := J.app.symm (affMap snd (J.app (infinitesimal e v)))
  left_inv q := by
    dsimp only
    rw [from_zero (J.tangent_zero q), tangentPoint, Equiv.apply_symm_apply,
      offset_snd, Equiv.symm_apply_apply]
  right_inv v := by
    dsimp only
    have H := J.natural (residue R) (infinitesimal e v)
    rw [inf_zero] at H
    rw [tangentPoint, Equiv.apply_symm_apply, ← H, offset_eta, Equiv.symm_apply_apply, read_inf]

theorem tangent_spec (q : Model e d R) :
    J.app (infinitesimal e (J.tangent q)) = offset (J.app (zeroPoint e d R)) (J.app q) := by
  change J.app (infinitesimal e (readTangent (J.tangentPoint q))) = _
  rw [from_zero (J.tangent_zero _), tangentPoint, Equiv.apply_symm_apply]

omit [Algebra ℂ R] in
theorem inf_inj : Function.Injective (infinitesimal (R := R) (d := d) e) :=
  Function.LeftInverse.injective read_inf

theorem tangent_map (f : R →ₐ[ℂ] S) (q : Model e d R) :
    affMap f (J.tangent q) = J.tangent (modelMap f q) := by
  apply inf_inj (e := e)
  apply J.app.injective
  rw [← map_inf, ← J.natural, tangent_spec, tangent_spec, ← model_zero f,
    ← J.natural, ← J.natural, offset_apply, offset_apply]
  rfl

theorem tangent_act (g : GroupT d R) (q : Model e d R) :
    infinitesimal e (J.tangent (act g q)) =
      act (groupMap (inlAlgHom ℂ R R) g) (infinitesimal e (J.tangent q)) := by
  let f := inlAlgHom ℂ R R
  let g' := groupMap f g
  obtain ⟨L,hL⟩ := J.linear g'
  have ha (p : Model e d R) :
      affMap f (J.app (act g p)) = L (affMap f (J.app p)) := by
    have he : modelMap f (act g p) = act g' (modelMap f p) := by
      apply Prod.ext (scale_map _ _ _)
      funext i; exact map_mul f _ _
    rw [J.natural, he, hL, J.natural]
  have hz : act g (zeroPoint e d R) = zeroPoint e d R := by
    apply Prod.ext
    · apply Double.ext <;> simp [zeroPoint,act,scale,origin]
    · funext i; simp [zeroPoint,act]
  apply J.app.injective
  change _ = J.app (act g' _)
  rw [tangent_spec,hL,tangent_spec,offset,offset,map_add,map_smul]
  change affMap f (J.app _) + _ = L (affMap f (J.app _)) + _
  rw [← ha, hz, ha]

/-- The extra torus at −1 acts by negation on precisely the last d coordinates. -/
theorem extra (q : Model e d R) :
    J.tangent (q.1,-q.2) = ((J.tangent q).1,-(J.tangent q).2) := by
  let g : GroupT d R := (1, fun _ => -1)
  have he : act g q = (q.1,-q.2) := by
    apply Prod.ext
    · exact scale_one _
    · funext i; simp [g,act]
  apply inf_inj (e := e)
  rw [← he, tangent_act]
  apply Prod.ext
  · exact scale_one _
  · funext i
    change inl (-1:R) * inr ((J.tangent q).2 i) = inr (-((J.tangent q).2 i))
    rw [inl_neg, inl_one, neg_one_mul, inr_neg]

def reflect (v : Fin 4 → R) : Fin 4 → R := ![v 0,-v 1,v 2,v 3]

theorem first (q : Model e d R) :
    J.tangent (q.1.deck,q.2) = (reflect (J.tangent q).1,(J.tangent q).2) := by
  let g : GroupT d R := (-1, 1)
  have he : act g q = (q.1.deck,q.2) := by
    apply Prod.ext
    · exact minus_one _
    · funext i; simp [g,act]
  apply inf_inj (e := e)
  rw [← he, tangent_act]
  apply Prod.ext
  · have hg : (groupMap (inlAlgHom ℂ R R) g).1 = -1 := by
      apply Units.ext
      change inl (-1:R) = (-1:R[ε])
      rw [inl_neg,inl_one]
    rw [act]
    simp only [hg,minus_one]
    apply Double.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · exact (inr_neg R _).symm
  · funext i
    exact one_mul _

private theorem eq_zero {v : Fin d → R} (h : -v = v) : v = 0 := by
  have hh : (2:ℂ) • v = 0 := by rw [two_smul, ← neg_eq_iff_add_eq_zero, h]
  exact (smul_right_injective (Fin d → R) (two_ne_zero : (2:ℂ) ≠ 0))
    (hh.trans (smul_zero _).symm)

theorem slice_zero (q : Double e R) : (J.tangent (q,(0:Fin d → R))).2 = 0 := by
  have h := J.extra (q,(0:Fin d → R))
  rw [neg_zero] at h
  exact eq_zero (congrArg Prod.snd h.symm)

/-- Restrict to the fixed space of the extra sign and project off the zero factors. -/
def slice : Double e R ≃ Four R where
  toFun q := toVec.symm (J.tangent (q,0)).1
  invFun v := (J.tangent.symm (toVec v,0)).1
  left_inv q := by
    dsimp only
    rw [Equiv.apply_symm_apply, show ((J.tangent (q,0)).1,(0 : Fin d → R)) = J.tangent (q,0)
      from Prod.ext rfl (J.slice_zero q).symm]
    exact congrArg Prod.fst (J.tangent.symm_apply_apply (q,0))
  right_inv v := by
    let q := J.tangent.symm (toVec v,0)
    have hq : J.tangent q = (toVec v,0) := J.tangent.apply_symm_apply _
    have hz : q.2 = 0 := by
      apply eq_zero
      apply congrArg Prod.snd (show (q.1,-q.2) = q from ?_)
      apply J.tangent.injective
      rw [J.extra, hq]
      simp
    change toVec.symm (J.tangent (q.1,0)).1 = v
    rw [← hz, show (q.1,q.2) = q from rfl, hq]
    exact toVec.symm_apply_apply _

theorem slice_map (f : R →ₐ[ℂ] S) (q : Double e R) :
    (J.slice q).map f = J.slice (q.map f) := by
  have he : modelMap f (q,(0:Fin d → R)) = (q.map f,0) :=
    Prod.ext rfl (funext fun _ => map_zero f)
  have h := J.tangent_map f (q,0)
  rw [he] at h
  exact congrArg (fun v => toVec.symm v.1) h

theorem slice_deck (q : Double e R) :
    J.slice q.deck = ⟨(J.slice q).x, -(J.slice q).T, (J.slice q).Z, (J.slice q).U⟩ :=
  congrArg (fun v => toVec.symm v.1) (J.first (q,0))

end LinearChart
end Torus.Double
