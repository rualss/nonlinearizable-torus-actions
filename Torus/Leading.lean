module

public import Torus.Graded

/-! # Leading derivations for finitely generated complex algebras

Lift the images of the generators using representatives of least degree.
The lift need not be locally nilpotent. Its extremal component descends
to the initial quotient, where local nilpotence follows by iteration.
-/

@[expose] public section
noncomputable section
namespace Torus.Graded
open MvPolynomial Weight

variable {σ A : Type*} [CommRing A] [Algebra ℂ A]
variable {w : σ → ℤ} {π : Poly σ →ₐ[ℂ] A} {D : Diff A}
variable {δ : Diff (Poly σ)} {h m : ℤ}

structure Lift (w : σ → ℤ) (π : Poly σ →ₐ[ℂ] A) (D : Diff A) (δ : Diff (Poly σ)) : Prop where
  intertwine : ∀ p, π (δ p) = D (π p)
  minimal : ∀ i m, Below w (δ (X i)) m → piece w m (δ (X i)) ≠ 0 →
    ¬ Filtered w π (m-1) (π (δ (X i)))

theorem lift_exists (sep : Separated w π) (D : Diff A) :
    ∃ δ, Lift w π D δ := by
  have H (i : σ) : ∃ q, π q = D (π (X i)) ∧ ∀ m, Below w q m → piece w m q ≠ 0 →
      ¬ Filtered w π (m-1) (π q) := by
    by_cases h : D (π (X i)) = 0
    · exact ⟨0,(map_zero _).trans h.symm,fun m _ hm => (hm (map_zero _)).elim⟩
    obtain ⟨n,⟨q,hq,he⟩,hl⟩ := sep _ h
    refine ⟨q,he,fun m hm hn => ?_⟩
    have le : m ≤ n := le_of_not_gt fun h => hn (hq m h)
    rintro ⟨b,hb,hb'⟩
    exact hl ⟨b,hb.mono (by omega),hb'.trans he⟩
  choose q hq hmin using H
  let δ : Diff (Poly σ) := mkDerivation ℂ q
  have hδ (i) : δ (X i) = q i := mkDerivation_X _ _ _
  refine ⟨δ,⟨?_,fun i => by rw [hδ]; exact hmin i⟩⟩
  intro p
  induction p using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq,Derivation.map_algebraMap,map_zero,AlgHom.commutes,
      Derivation.map_algebraMap]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p i hp => rw [Diff.prod,map_add,map_mul,map_mul,hp,hδ,hq,map_mul,Diff.prod]

theorem Lift.ne (hl : Lift w π D δ) (hs : Function.Surjective π) (hn : D ≠ 0) : δ ≠ 0 := by
  rintro rfl
  apply hn
  apply Derivation.ext
  intro x
  obtain ⟨p,rfl⟩ := hs x
  exact (hl.intertwine p).symm.trans (map_zero _)

theorem symbol_hom {q : Poly σ} (hq : IsWeightedHomogeneous w q m) :
    IsWeightedHomogeneous w (symbol w δ h q) (m+h) := by
  rw [← on_homogeneous w δ h hq]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem symbol_piece (p : Poly σ) (m : ℤ) :
    piece w m (symbol w δ h p) = symbol w δ h (piece w (m-h) p) := by
  rw [← split w p,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hp := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) i p
  have hs := symbol_hom (δ := δ) (h := h) hp
  by_cases e : m-h = i
  · subst i
    rw [show piece w (m-h) (piece w (m-h) p) = _ from hp.weightedHomogeneousComponent_same]
    exact (show IsWeightedHomogeneous w (symbol w δ h (piece w (m-h) p)) m by
      simpa only [sub_add_cancel] using hs).weightedHomogeneousComponent_same
  · rw [show piece w (m-h) (piece w i p) = 0 from hp.weightedHomogeneousComponent_ne _ e,
        map_zero]
    exact hs.weightedHomogeneousComponent_ne _ (by omega)

theorem descends (hl : Lift w π D δ) (hh : ∀ k, h < k → symbol w δ k = 0)
    (p : Poly σ) (hp : proj w π p = 0) : proj w π (symbol w δ h p) = 0 := by
  rw [eq_zero] at hp ⊢
  intro m
  obtain ⟨q,hq,hq',he⟩ := hp (m-h)
  obtain ⟨hu,hv⟩ := principal hq hh
  rw [sub_add_cancel] at hu hv
  exact ⟨δ q,hu,by rw [hl.intertwine,hq',map_zero],by rw [hv,he,symbol_piece]⟩

theorem leading [Fintype σ] (hs : Function.Surjective π) (sep : Separated w π)
    (hd : LocNil D) (hne : D ≠ 0) :
    ∃ (E : Diff (Gr w π)) (h : ℤ), LocNil E ∧ E ≠ 0 ∧
      (∀ m x, Pure w π m x → Pure w π (m+h) (E x)) ∧
      (∀ m p, Below w p m → ∃ q, Below w q (m+h) ∧ π q = D (π p) ∧
        E (proj w π (piece w m p)) = proj w π (piece w (m+h) q)) ∧
      ∀ m p, Below w p m → D (π p) = 0 → E (proj w π (piece w m p)) = 0 := by
  obtain ⟨δ,hl⟩ := lift_exists sep D
  obtain ⟨h,hn,hh⟩ := max_shift w δ (hl.ne hs hne)
  let E := Derivation.liftOfSurjective (surj w π) (descends hl hh)
  have he (p) : E (proj w π p) = proj w π (symbol w δ h p) :=
    Derivation.liftOfSurjective_apply _ _ _
  have hh' (m : ℤ) (p) (hp : Below w p m) :
      E (proj w π (piece w m p)) = proj w π (piece w (m+h) (δ p)) := by
    rw [he,(principal hp hh).2]
  refine ⟨E,h,?_,?_,?_,?_,?_⟩
  · have H (p : Poly σ) (k : ℕ) : π (δ^[k] p) = D^[k] (π p) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',hl.intertwine,ih,
          Function.iterate_succ_apply']
    have K (p : Poly σ) (k : ℕ) :
        E^[k] (proj w π p) = proj w π ((symbol w δ h)^[k] p) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih,he,Function.iterate_succ_apply']
    have hx (i : σ) : NilAt E (proj w π (X i)) := by
      obtain ⟨k,hk⟩ := hd (π (X i))
      have hi := isWeightedHomogeneous_X ℂ w i
      obtain ⟨n,hu,hv⟩ := iterate (below_hom hi) hh k
      rw [show piece w (w i) (X i) = _ from hi.weightedHomogeneousComponent_same] at hv
      exact ⟨k,by rw [K,← hv]; exact relation hu ((H _ _).trans hk)⟩
    intro x
    obtain ⟨p,rfl⟩ := surj w π x
    induction p using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq,AlgHom.commutes]; exact NilAt.of_killed (E.map_algebraMap _)
    | add _ _ h k => rw [map_add]; exact h.add k
    | mul_X _ i h => rw [map_mul]; exact h.mul (hx i)
  · intro hz
    apply hn
    apply derivation_ext
    intro i
    rw [symbol_X]
    by_contra hi
    have hb := (principal (below_hom (isWeightedHomogeneous_X ℂ w i)) hh).1
    apply hl.minimal i _ hb hi
    rw [← class_zero hb,← symbol_X,← he,hz]
    rfl
  · rintro m _ ⟨p,hp,rfl⟩
    exact ⟨_,symbol_hom hp,(he p).symm⟩
  · exact fun m p hp => ⟨δ p,(principal hp hh).1,hl.intertwine p,hh' m p hp⟩
  · intro m p hp hz
    rw [hh' m p hp]
    exact relation (principal hp hh).1 ((hl.intertwine p).trans hz)

end Torus.Graded
