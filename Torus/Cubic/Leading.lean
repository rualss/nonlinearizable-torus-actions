module

public import Torus.Cubic.Shift

/-! # Leading locally nilpotent derivations on the initial cubic -/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open Weight Ring3

variable {m n h : ℤ} {D : Diff A} {p q : A} {v w : Gr}

theorem proj_ext (H : ∀ i, proj i v = proj i w) : v = w := by
  by_contra hn
  obtain ⟨i,_,hi⟩ := top (sub_ne_zero.mpr hn)
  exact hi (by rw [map_sub,H,sub_self])

theorem graded_sum (v : Gr) : ∑ᶠ i, proj i v = v := by
  apply proj_ext
  intro i
  rw [map_finsum (proj i) (proj_finite v), finsum_eq_single _ i]
  · exact (pure_proj _ _).same
  · intro j hj
    exact (pure_proj _ _).off hj.symm

theorem graded_induction {P : Gr → Prop} (z : P 0)
    (a : ∀ v w, P v → P w → P (v+w)) (hom : ∀ i v, Pure i v → P v)
    (v : Gr) : P v := by
  rw [← graded_sum v, finsum_eq_sum _ (proj_finite v)]
  exact Finset.sum_induction _ P a z (fun _ _ => hom _ _ (pure_proj _ _))

/-- The linear section of the symbol map, given by the same normal form. -/
def rep : Gr →ₗ[ℂ] A where
  toFun v := ⟨v.a,v.b,v.c⟩
  map_add' _ _ := rfl
  map_smul' c v := by
    change _ = c • _
    rw [Ring3.smul_eq,Ring3.smul_eq]

theorem Pure.rep_bound (hv : Pure m v) : Bound m (rep v) :=
  ⟨hv.bound.a,hv.bound.b,hv.bound.c⟩

theorem Pure.rep_proj (hv : Pure m v) : proj m (rep v) = v := hv.same

def leadingMap (D : Diff A) (h : ℤ) : Gr →ₗ[ℂ] Gr :=
  let L (m : ℤ) := (proj (r := f) (m+h)).comp (D.toLinearMap.comp (rep.comp (proj (r := M^2) m)))
  have fin (v : Gr) : Function.HasFiniteSupport (fun m => L m v) := by
    apply (show (Function.support (fun i => proj i v)).Finite from proj_finite v).subset
    intro m hm
    change proj m v ≠ 0
    intro he
    exact hm (by simp [L,he])
  { toFun := fun v => ∑ᶠ m, L m v
    map_add' := fun v w => by
      simp only [map_add]
      exact finsum_add_distrib (fin v) (fin w)
    map_smul' := fun c v => by
      simp only [map_smul, RingHom.id_apply]
      exact (smul_finsum c _).symm }

theorem leading_hom (D : Diff A) (h : ℤ) (hv : Pure m v) :
    leadingMap D h v = proj (m+h) (D (rep v)) := by
  change (∑ᶠ i, proj (i+h) (D (rep (proj i v)))) = _
  rw [finsum_eq_single _ m, hv.same]
  intro i hi
  rw [hv.off hi, map_zero, map_zero, map_zero]

theorem leading_at (hh : Shift D h) (hp : Bound m p) :
    leadingMap D h (proj m p) = proj (m+h) (D p) := by
  have H := pure_proj m p
  have he := (H.rep_bound.sub hp).lower (by rw [map_sub,H.rep_proj,sub_self])
  have hl := (hh _ _ he).above (show m-1+h < m+h by omega)
  rw [map_sub,map_sub,sub_eq_zero] at hl
  exact (leading_hom _ _ H).trans hl

theorem leading_prod (hh : Shift D h) (hv : Pure m v) (hw : Pure n w) :
    leadingMap D h (v*w) = v*leadingMap D h w + w*leadingMap D h v := by
  obtain ⟨hb,he⟩ := product tf hv.rep_bound hw.rep_bound
  rw [hv.rep_proj,hw.rep_proj] at he
  rw [← he,leading_at hh hb,Diff.prod,map_add,leading_hom D h hv,leading_hom D h hw]
  have h₁ := (product tf (hh _ _ hv.rep_bound) hw.rep_bound).2
  have h₂ := (product tf hv.rep_bound (hh _ _ hw.rep_bound)).2
  rw [hw.rep_proj,show m+h+n = m+n+h by omega] at h₁
  rw [hv.rep_proj,show m+(n+h) = m+n+h by omega] at h₂
  rw [h₁,h₂,add_comm,mul_comm _ w]

def induced (hh : Shift D h) : Diff Gr where
  toLinearMap := leadingMap D h
  map_one_eq_zero' := by
    have H : Pure 0 (1:Gr) := pure_incl _ (MvPolynomial.isWeightedHomogeneous_one _ _)
    rw [leading_hom _ _ H, show rep 1 = 1 from rfl, D.map_one_eq_zero,map_zero]
  leibniz' v w := by
    simp only [smul_eq_mul]
    induction v using graded_induction with
    | z => simp
    | a v w hv hw => rw [add_mul,map_add,hv,hw,add_mul,map_add,mul_add]; ring
    | hom m v hv =>
      induction w using graded_induction with
      | z => simp
      | a w u hw hu => rw [mul_add,map_add,hw,hu,map_add,mul_add,add_mul]; ring
      | hom n w hw => exact leading_prod hh hv hw

theorem induced_iter (hh : Shift D h) (hp : Bound m p) (j : ℕ) :
    ∃ n, Bound n (D^[j] p) ∧ (induced hh)^[j] (proj m p) = proj n (D^[j] p) := by
  induction j with
  | zero => exact ⟨m,hp,rfl⟩
  | succ j ih =>
    obtain ⟨n,hn,he⟩ := ih
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',he]
    exact ⟨n+h,hh _ _ hn,leading_at hh hn⟩

def Homogeneous (E : Diff Gr) (h : ℤ) := ∀ n v, Pure n v → Pure (n+h) (E v)

/-- Lemma 2 in the cubic filtration. -/
theorem leading (hd : LocNil D) (hne : D ≠ 0) :
    ∃ (E : Diff Gr) (h : ℤ), LocNil E ∧ E ≠ 0 ∧ Homogeneous E h ∧
      ∀ m p, Bound m p → D p = 0 → E (proj m p) = 0 := by
  obtain ⟨h,hh,hl⟩ := least_shift hne
  refine ⟨induced hh,h,?_,?_,?_,?_⟩
  · intro v
    induction v using graded_induction with
    | z => exact ⟨0,rfl⟩
    | a v w hv hw => exact hv.add hw
    | hom m v hv =>
      obtain ⟨j,hj⟩ := hd (rep v)
      obtain ⟨n,_,he⟩ := induced_iter hh hv.rep_bound j
      rw [hj,map_zero,hv.rep_proj] at he
      exact ⟨j,he⟩
  · intro he
    apply hl
    intro m p hp
    have hx : proj (m+h) (D p) = induced hh (proj m p) := (leading_at hh hp).symm
    rw [he] at hx
    exact ((hh _ _ hp).lower hx).cast (by omega)
  · intro n v hv
    change Pure _ (leadingMap D h v)
    rw [leading_hom _ _ hv]
    exact pure_proj _ _
  · intro m p hp he
    exact (leading_at hh hp).trans (by rw [he,map_zero])

end Torus.Cubic
