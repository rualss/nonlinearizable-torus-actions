module

public import Torus.Nilpotence
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Integral weights on a polynomial ring

We use all integer weights, including negative weights. The filtration is
defined by the vanishing of the projections above a specified bound.
-/

@[expose] public section

noncomputable section
namespace Torus.Weight
open MvPolynomial
variable {σ : Type*}
abbrev Poly (σ : Type*) := MvPolynomial σ ℂ
variable (w : σ → ℤ)

abbrev piece (n : ℤ) := weightedHomogeneousComponent (R := ℂ) w n

def Below (x : Poly σ) (m : ℤ) := ∀ n : ℤ, m < n → piece w n x = 0

def levels (x : Poly σ) : Finset ℤ :=
  (weightedHomogeneousComponent_finsupp (w := w) x).toFinset

@[simp] theorem mem_levels {m : ℤ} {x : Poly σ} :
    m ∈ levels w x ↔ piece w m x ≠ 0 := by
  exact Set.Finite.mem_toFinset _

theorem split (x : Poly σ) : ∑ i ∈ levels w x, piece w i x = x := by
  exact (finsum_eq_sum _ (weightedHomogeneousComponent_finsupp (w := w) x)).symm.trans
    (sum_weightedHomogeneousComponent w x)

theorem has_top {x : Poly σ} (hx : x ≠ 0) :
    ∃ m, Below w x m ∧ piece w m x ≠ 0 := by
  have hn : (levels w x).Nonempty := by
    by_contra he
    have := split w x
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at this
    exact hx this.symm
  exact ⟨_, fun n h => by
    by_contra hh
    exact h.not_ge (Finset.le_max' _ n ((mem_levels w).mpr hh)),
    (mem_levels w).mp (Finset.max'_mem _ hn)⟩

variable {w} {x y : Poly σ} {m n : ℤ}
theorem Below.mono (hx : Below w x m) (hm : m ≤ n) : Below w x n :=
  fun i hi => hx i (hm.trans_lt hi)

theorem below_hom (h : IsWeightedHomogeneous w x m) : Below w x m :=
  fun n hn => h.weightedHomogeneousComponent_ne n hn.ne'

theorem Below.add (hx : Below w x m) (hy : Below w y m) : Below w (x+y) m :=
  fun i hi => by rw [map_add, hx _ hi, hy _ hi, add_zero]

theorem Below.sub (hx : Below w x m) (hy : Below w y m) : Below w (x-y) m :=
  fun i hi => by rw [map_sub, hx _ hi, hy _ hi, sub_zero]

theorem Below.mul (hx : Below w x m) (hy : Below w y n) : Below w (x*y) (m+n) := by
  intro k hk
  rw [← split w x, ← split w y, Finset.sum_mul, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mul_sum, map_sum]
  apply Finset.sum_eq_zero
  intro j hj
  have hi' : i ≤ m := le_of_not_gt (fun h => (mem_levels w).mp hi (hx i h))
  have hj' : j ≤ n := le_of_not_gt (fun h => (mem_levels w).mp hj (hy j h))
  exact below_hom ((weightedHomogeneousComponent_isWeightedHomogeneous i x).mul
    (weightedHomogeneousComponent_isWeightedHomogeneous j y)) k (by omega)

def low (w : σ → ℤ) : Subalgebra ℂ (Poly σ) where
  carrier := {x | Below w x 0}
  add_mem' hx hy := Below.add hx hy
  mul_mem' hx hy := (Below.mul hx hy).mono (by decide)
  zero_mem' := fun _ _ => map_zero _
  one_mem' := below_hom (isWeightedHomogeneous_one ℂ w)
  algebraMap_mem' c := below_hom (isWeightedHomogeneous_C w c)

theorem low_mem (hx : IsWeightedHomogeneous w x m) (h : m ≤ 0) : x ∈ low w :=
  (below_hom hx).mono h

theorem high_out (hx : IsWeightedHomogeneous w x m) (h : 0 < m) (hn : x ≠ 0) :
    x ∉ low w := by
  intro he
  exact hn (hx.weightedHomogeneousComponent_same.symm.trans (he m h))

theorem piece_mul (hy : IsWeightedHomogeneous w y n) (x : Poly σ) (k : ℤ) :
    piece w k (x*y) = piece w (k-n) x * y := by
  have H (s : Finset ℤ) :
      piece w k ((∑ i ∈ s, piece w i x)*y) =
        piece w (k-n) (∑ i ∈ s, piece w i x) * y := by
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hi := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) i x
    by_cases h : k = i+n
    · subst k
      rw [add_sub_cancel_right]
      exact (hi.mul hy).weightedHomogeneousComponent_same.trans
        (congrArg (· * y) hi.weightedHomogeneousComponent_same.symm)
    · rw [show piece w k (piece w i x * y) = 0 from
          (hi.mul hy).weightedHomogeneousComponent_ne k h,
        show piece w (k-n) (piece w i x) = 0 from
          hi.weightedHomogeneousComponent_ne (k-n) (by omega), zero_mul]
  simpa only [split w x] using H (levels w x)

variable (w) (D : Diff (Poly σ))

/-- The component of a derivation of a specified degree shift. -/
def symbol (h : ℤ) : Diff (Poly σ) :=
  mkDerivation ℂ fun i => piece w (w i+h) (D (X i))

theorem symbol_X (h : ℤ) (i : σ) : symbol w D h (X i) = piece w (w i+h) (D (X i)) :=
  mkDerivation_X _ _ _

private theorem product_step (h : ℤ) (hx : IsWeightedHomogeneous w x m)
    (hy : IsWeightedHomogeneous w y n)
    (ax : piece w (m+h) (D x) = symbol w D h x)
    (ay : piece w (n+h) (D y) = symbol w D h y) :
    piece w (m+n+h) (D (x*y)) = symbol w D h (x*y) := by
  rw [Diff.prod, Diff.prod, map_add, piece_mul hy, mul_comm x (D y), piece_mul hx,
    show m+n+h-n = m+h by omega, show m+n+h-m = n+h by omega, ax, ay, mul_comm _ x]

theorem on_homogeneous (h : ℤ) (hx : IsWeightedHomogeneous w x m) :
    piece w (m+h) (D x) = symbol w D h x := by
  induction hx using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | monomial d c hd =>
    subst m
    induction d using Finsupp.induction₂ with
    | zero =>
      rw [← C_apply, ← algebraMap_eq, D.map_algebraMap, Derivation.map_algebraMap, map_zero]
    | add_single i k d _ hk ih =>
      rw [monomial_add_single, map_add, Finsupp.weight_single]
      refine product_step w D h (isWeightedHomogeneous_monomial _ _ _ rfl)
        ((isWeightedHomogeneous_X _ _ _).pow _) ih ?_
      clear ih hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, succ_nsmul]
        exact product_step w D h ((isWeightedHomogeneous_X _ _ _).pow _)
          (isWeightedHomogeneous_X _ _ _) ih (symbol_X w D h i).symm

/-- The maximum is taken only over actual nonzero generator components. -/
theorem max_shift [Fintype σ] (hne : D ≠ 0) :
    ∃ h, symbol w D h ≠ 0 ∧ ∀ k, h < k → symbol w D k = 0 := by
  classical
  let s := Finset.univ.biUnion fun i => (levels w (D (X i))).image fun m => m - w i
  have hs : s.Nonempty := by
    by_contra he
    apply hne
    apply derivation_ext
    intro i
    change D (X i) = 0
    by_contra hn
    obtain ⟨m,_,hm⟩ := has_top w hn
    exact he ⟨m-w i, Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨m,(mem_levels w).mpr hm,rfl⟩⟩⟩
  let h := s.max' hs
  refine ⟨h,?_,?_⟩
  · intro he
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp (s.max'_mem hs)
    obtain ⟨m,hm,hmi⟩ := Finset.mem_image.mp hi
    have hh := symbol_X w D h i
    rw [he, show w i + h = m by dsimp [h]; omega] at hh
    exact (mem_levels w).mp hm hh.symm
  · intro k hk
    apply derivation_ext
    intro i
    rw [symbol_X]
    change piece w (w i+k) (D (X i)) = 0
    by_contra hn
    have hm : k ∈ s := Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
        ⟨w i+k,(mem_levels w).mpr hn,by omega⟩⟩
    exact hk.not_ge (Finset.le_max' _ _ hm)

variable {D w} {h : ℤ}

private theorem component_at (hx : Below w x m) (hh : ∀ k, h < k → symbol w D k = 0)
    (n : ℤ) (hn : m+h ≤ n) :
    piece w n (D x) = symbol w D (n-m) (piece w m x) := by
  have H (s : Finset ℤ) (hs : s ⊆ levels w x) :
      piece w n (D (∑ i ∈ s, piece w i x)) =
        symbol w D (n-m) (piece w m (∑ i ∈ s, piece w i x)) := by
    rw [map_sum, map_sum, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hp := weightedHomogeneousComponent_isWeightedHomogeneous (w := w) i x
    have he := on_homogeneous w D (n-i) hp
    rw [show i+(n-i) = n by omega] at he
    rw [he]
    by_cases hm : m = i
    · subst i
      rw [show piece w m (piece w m x) = _ from hp.weightedHomogeneousComponent_same]
    · have hle : i ≤ m := le_of_not_gt fun h' => (mem_levels w).mp (hs hi) (hx i h')
      rw [hh (n-i) (by omega), show piece w m (piece w i x) = 0 from
        hp.weightedHomogeneousComponent_ne m hm, map_zero]
      rfl
  simpa only [split w x] using H (levels w x) (Finset.Subset.refl _)

theorem principal (hx : Below w x m) (hh : ∀ k, h < k → symbol w D k = 0) :
    Below w (D x) (m+h) ∧ piece w (m+h) (D x) = symbol w D h (piece w m x) := by
  constructor
  · intro n hn
    rw [component_at hx hh n hn.le, hh _ (by omega)]
    rfl
  · rw [component_at hx hh _ (le_refl _), show m+h-m = h by omega]

/-- Iteration commutes with the extremal component even if some intermediate
components vanish. -/
theorem iterate (hx : Below w x m) (hh : ∀ k, h < k → symbol w D k = 0)
    (j : ℕ) :
    ∃ n, Below w (D^[j] x) n ∧ piece w n (D^[j] x) = (symbol w D h)^[j] (piece w m x) := by
  induction j with
  | zero => exact ⟨m,hx,rfl⟩
  | succ j ih =>
    obtain ⟨n,hn,he⟩ := ih
    obtain ⟨hl,ha⟩ := principal hn hh
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← he]
    exact ⟨_,hl,ha⟩

/-- Lemma 2 in a polynomial algebra, with arbitrary integral generator weights. -/
theorem leading [Fintype σ] (w : σ → ℤ) (hD : LocNil D) (hne : D ≠ 0) :
    ∃ (E : Diff (Poly σ)) (h : ℤ), LocNil E ∧ E ≠ 0 ∧
      (∀ m x, IsWeightedHomogeneous w x m → IsWeightedHomogeneous w (E x) (m+h)) ∧
      ∀ m x, Below w x m → D x = 0 → E (piece w m x) = 0 := by
  obtain ⟨h,he,hh⟩ := max_shift w D hne
  refine ⟨symbol w D h,h,?_,he,?_,?_⟩
  · apply nil_on_generators
    intro i
    have hi := isWeightedHomogeneous_X ℂ w i
    obtain ⟨j,hj⟩ := hD (X i)
    obtain ⟨n,_,hn⟩ := iterate (below_hom hi) hh j
    rw [hj, map_zero, show piece w (w i) (X i) = _ from
      hi.weightedHomogeneousComponent_same] at hn
    exact ⟨j,hn.symm⟩
  · intro m x hx
    rw [← on_homogeneous w D h hx]
    exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
  · intro m x hx hz
    rw [← (principal hx hh).2, hz, map_zero]

end Torus.Weight
