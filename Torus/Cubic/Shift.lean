module

public import Torus.Cubic.Grading
public import Mathlib.Order.Int.LeastGreatest

/-! # The least shift for the normal form filtration -/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open Weight MvPolynomial Ring3

variable {m n h : ℤ} {r b : B}

theorem pure_incl (r : B) (hb : Hom m b) : Pure m (incl r b) :=
  ⟨hb,isWeightedHomogeneous_zero _ _ _,isWeightedHomogeneous_zero _ _ _⟩

theorem pure_t (r : B) : Pure (-34) (t r) :=
  ⟨isWeightedHomogeneous_zero _ _ _,isWeightedHomogeneous_one _ _,isWeightedHomogeneous_zero _ _ _⟩

theorem bounded_incl (r : B) (hb : Low m b) : Bound m (incl r b) :=
  ⟨hb,fun _ _ => map_zero _,fun _ _ => map_zero _⟩

theorem bounded (p : Ring3 r) : ∃ m, Bound m p := by
  by_cases he : p = 0
  · rw [he]; exact ⟨0,Bound.zero _⟩
  obtain ⟨m,hm,_⟩ := top he
  exact ⟨m,hm⟩

theorem Bound.cast {p : Ring3 r} (hp : Bound m p) (e : m = n) : Bound n p := e ▸ hp

variable {D : Diff A} {p q : A}

/-- Simultaneous bounds on a term and its derivative. -/
structure Control (D : Diff A) (h m : ℤ) (p : A) : Prop where
  input : Bound m p
  output : Bound (m+h) (D p)

theorem Control.mul (hp : Control D h m p) (hq : Control D h n q) :
    Control D h (m+n) (p*q) := by
  refine ⟨(product tf hp.input hq.input).1,?_⟩
  rw [Diff.prod]
  exact ((product tf hp.output hq.input).1.cast (by omega : m+h+n = m+n+h)).add
    ((product tf hp.input hq.output).1.cast (by omega))

theorem Control.add (hp : Control D h m p) (hq : Control D h m q) :
    Control D h m (p+q) :=
  ⟨hp.input.add hq.input,by rw [map_add]; exact hp.output.add hq.output⟩

theorem Control.zero (D : Diff A) (h m : ℤ) : Control D h m 0 :=
  ⟨Bound.zero _,by rw [map_zero]; exact Bound.zero _⟩

theorem Control.mono (hp : Control D h m p) (hm : m ≤ n) : Control D h n p :=
  ⟨hp.input.mono hm,hp.output.mono (by omega)⟩

theorem control_base (hx : ∀ i, Control D h (wt i) (incl f (X i))) (hb : Hom m b) :
    Control D h m (incl f b) := by
  induction hb using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact Control.zero _ _ _
  | add _ _ _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d c hd =>
    subst m
    induction d using Finsupp.induction₂ with
    | zero =>
      rw [← C_apply, map_zero]
      refine ⟨(pure_incl _ (isWeightedHomogeneous_C _ _)).bound, ?_⟩
      rw [← algebraMap_eq, AlgHom.commutes, D.map_algebraMap]
      exact Bound.zero _
    | add_single i k d _ hk ih =>
      rw [monomial_add_single, map_add, Finsupp.weight_single, map_mul, map_pow]
      apply ih.mul
      clear ih hk
      induction k with
      | zero =>
        rw [pow_zero, zero_smul]
        refine ⟨?_, by rw [D.map_one_eq_zero]; exact Bound.zero _⟩
        exact (pure_incl _ (isWeightedHomogeneous_one _ _)).bound
      | succ k ih =>
        rw [pow_succ, succ_nsmul]
        exact ih.mul (hx _)

theorem control_low (hx : ∀ i, Control D h (wt i) (incl f (X i))) (hb : Low m b) :
    Control D h m (incl f b) := by
  rw [← split wt b, map_sum]
  apply Finset.sum_induction _ (Control D h m) (fun _ _ => Control.add) (Control.zero _ _ _)
  intro i hi
  exact (control_base hx (weightedHomogeneousComponent_isWeightedHomogeneous _ _)).mono
    (le_of_not_gt fun h => (mem_levels wt).mp hi (hb i h))

def Shift (D : Diff A) (h : ℤ) := ∀ m p, Bound m p → Bound (m+h) (D p)

theorem has_shift (D : Diff A) : ∃ h, Shift D h := by
  choose n hn using fun i => bounded (D (incl f (X i)))
  obtain ⟨k,hk⟩ := (Set.finite_range (fun i => n i - wt i)).bddAbove
  obtain ⟨l,hl⟩ := bounded (D (t f))
  let h := max k (l+34)
  have hx (i) : Control D h (wt i) (incl f (X i)) := by
    have hh : n i - wt i ≤ k := hk ⟨i,rfl⟩
    exact ⟨(pure_incl _ (isWeightedHomogeneous_X _ _ _)).bound,
      (hn i).mono (by dsimp [h]; omega)⟩
  have ht : Control D h (-34) (t f) :=
    ⟨(pure_t _).bound,hl.mono (by dsimp [h]; omega)⟩
  refine ⟨h,fun m p hp => ?_⟩
  have ha := control_low hx hp.a
  have hb := ((control_low hx hp.b).mul ht).mono (by omega : m+34 + -34 ≤ m)
  have hc := ((control_low hx hp.c).mul (ht.mul ht)).mono
    (by omega : m+68 + (-34 + -34) ≤ m)
  rw [← p.normal, sq]
  exact ((ha.add hb).add hc).output

theorem least_shift (hne : D ≠ 0) : ∃ h, Shift D h ∧ ¬Shift D (h-1) := by
  obtain ⟨x,hx⟩ : ∃ x, D x ≠ 0 := by
    by_contra! h
    exact hne (Derivation.ext h)
  obtain ⟨m,hm⟩ := bounded x
  obtain ⟨n,_,hn⟩ := top hx
  have hb : ∃ b, ∀ h, Shift D h → b ≤ h :=
    ⟨n-m,fun h hh => by
      by_contra! he
      exact hn ((hh m x hm).above (by omega))⟩
  obtain ⟨h,hh,hl⟩ := Int.exists_least_of_bdd hb (has_shift D)
  exact ⟨h,hh,fun he => by have := hl _ he; omega⟩

end Torus.Cubic
