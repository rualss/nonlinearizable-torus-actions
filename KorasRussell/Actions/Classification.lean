module

public import KorasRussell.Actions.Periods

/-!
# Classification of the images in this family

The comparison only uses polynomial changes of coordinates, with
no restrictions on the induced automorphism of the torus of complex points.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus

variable {q d q' d' n m : ℕ}

theorem conjugate_parameters (e : Chart q d n m) (f : Chart q' d' n m)
    (ho : Odd q) (hq : 3 ≤ q) (hd : 2 ≤ d) (ho' : Odd q') (hq' : 3 ≤ q') (hd' : 2 ≤ d')
    (h : (action e).Conjugate (action f)) : q = q' ∧ d = d' := by
  have he (r : ℕ) :
      (r = 1 ∨ r = 2 ∨ r = q ∨ r = 2*q*(d-1)) ↔
      (r = 1 ∨ r = 2 ∨ r = q' ∨ r = 2*q'*(d'-1)) := by
    rw [← periods e ho hq hd,← periods f ho' hq' hd']
    exact ⟨h.transfer,h.symm.transfer⟩
  have hu := upper_pos hq hd
  have hu' := upper_pos hq' hd'
  have ht := (he (2*q*(d-1))).mp (by simp)
  have ht' := (he (2*q'*(d'-1))).mpr (by simp)
  have htq := (he q).mp (by simp)
  have heq : q = q' := by omega
  subst q'
  have htop : 2*q*(d-1) = 2*q*(d'-1) := by omega
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*q) htop
  exact ⟨rfl,by omega⟩

theorem conjugate_charts (e f : Chart q d n m) : (action e).Conjugate (action f) := by
  let J : Change n := {
    app := (chart e).trans (chart f).symm
    natural := fun g p => by simp only [Equiv.trans_apply,map_unchart,map_chart] }
  refine ⟨J,MulEquiv.refl _,fun g p => ?_⟩
  change (chart f).symm (chart e ((action e).act g p)) =
    (action f).act g ((chart f).symm (chart e p))
  rw [chart_act,act_unchart]

theorem classification (e : Chart q d n m) (f : Chart q' d' n m)
    (ho : Odd q) (hq : 3 ≤ q) (hd : 2 ≤ d) (ho' : Odd q') (hq' : 3 ≤ q') (hd' : 2 ≤ d') :
    ((action e).Conjugate (action f) ↔ q = q' ∧ d = d') ∧
    ((action e).ImagesConjugate (action f) ↔ q = q' ∧ d = d') := by
  have H : (action e).Conjugate (action f) ↔ q = q' ∧ d = d' := by
    refine ⟨conjugate_parameters e f ho hq hd ho' hq' hd',?_⟩
    rintro ⟨rfl,rfl⟩
    exact conjugate_charts e f
  exact ⟨H,fun h => H.mp (h.conjugate (effective e ho) (effective f ho')),
    fun h => (H.mpr h).images⟩

end KorasRussell.Actions
