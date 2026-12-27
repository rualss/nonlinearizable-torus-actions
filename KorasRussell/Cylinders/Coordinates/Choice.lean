module

public import KorasRussell.Cylinders.Coordinates.Fibres
public import Mathlib.Algebra.Polynomial.Splits

/-!
# Choosing two distinct points above a simple value

A nonconstant composite P(U) with deg U at least two has a scalar
level disjoint from any prescribed finite exceptional set, supporting
two points with a common U-value and simple P-derivative.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Coordinates

variable {k A T : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing T] [Algebra k T]
variable {φ : A[X] ≃ₐ[k] T[X]} {f : A}

theorem finite_bad [IsDomain T] (h : φ (C f) = X) {a : A} (ha : a ≠ 0) :
    {c : k | (f-algebraMap k A c) ∣ a}.Finite := by
  have hn := (map_ne_zero_iff φ φ.injective).mpr (C_ne_zero.mpr ha)
  apply ((finite_setOfPred_isRoot hn).preimage (algebraMap k T).injective.injOn).subset
  intro c hc
  change IsRoot (φ (C a)) (algebraMap k T c)
  rw [← dvd_iff_isRoot, ← coordinate_level h c]
  exact _root_.map_dvd φ (_root_.map_dvd C hc)

variable [CharZero k] [IsAlgClosed k]
variable {P U : k[X]}

omit [CharZero k] in
theorem second_point (hU : 2 ≤ U.natDegree) {a : k} (ha : (derivative U).eval a ≠ 0) :
    ∃ b, b ≠ a ∧ U.eval b = U.eval a := by
  by_contra! h
  let G := U-C (U.eval a)
  have hg : G.natDegree = U.natDegree := natDegree_sub_C
  have hn : G ≠ 0 := ne_zero_of_natDegree_gt (show 0 < G.natDegree by omega)
  have hs := IsAlgClosed.splits G
  have hr : G.roots = Multiset.replicate G.natDegree a := by
    refine Multiset.eq_replicate.mpr ⟨hs.natDegree_eq_card_roots.symm,fun b hb => ?_⟩
    by_contra hba
    have hu := (mem_roots hn).mp hb
    rw [IsRoot.def,show G = U-C (U.eval a) from rfl,eval_sub,eval_C,sub_eq_zero] at hu
    exact h b hba hu
  have he := hs.eq_prod_roots
  rw [hr,Multiset.map_replicate,Multiset.prod_replicate] at he
  have hd := congrArg (fun Q => (derivative Q).eval a) he
  rw [derivative_C_mul, derivative_pow, eval_mul, eval_mul, eval_mul, eval_pow, eval_sub, eval_X,
    eval_C, eval_C, eval_C, sub_self, zero_pow (show G.natDegree-1 ≠ 0 by omega), mul_zero,
    zero_mul, mul_zero] at hd
  rw [show G = U-C (U.eval a) from rfl, derivative_sub, derivative_C, sub_zero] at hd
  exact ha hd

theorem choose_pair (hP : 0 < (P.comp U).natDegree) (hU : 2 ≤ U.natDegree)
    {S : Set k} (hS : S.Finite) :
    ∃ a b : k, b ≠ a ∧ U.eval b = U.eval a ∧ (derivative P).eval (U.eval a) ≠ 0 ∧
      (P.comp U).eval a ∉ S := by
  let G := P.comp U
  have hD : derivative G ≠ 0 := derivative_ne_zero.mpr hP.ne'
  obtain ⟨c,hc⟩ := (hS.union ((finite_setOfPred_isRoot hD).image (fun t => G.eval t))).exists_notMem
  have hg : 0 < (G-C c).natDegree := by rw [natDegree_sub_C]; exact hP
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (G-C c)
    (by rw [degree_eq_natDegree (ne_zero_of_natDegree_gt hg)]; exact_mod_cast hg.ne')
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at ha
  have hd : (derivative (P.comp U)).eval a ≠ 0 := fun h =>
    hc (.inr ⟨a,h,ha⟩)
  rw [derivative_comp,eval_mul,eval_comp] at hd
  obtain ⟨b,hb,he⟩ := second_point hU (left_ne_zero_of_mul hd)
  exact ⟨a,b,hb,he,right_ne_zero_of_mul hd,fun h => hc (.inl (ha ▸ h))⟩

end KorasRussell.Cylinders.Coordinates
