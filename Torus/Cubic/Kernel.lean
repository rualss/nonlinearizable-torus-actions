module

public import Torus.Cubic.Invariants

/-! # The homogeneous kernel and the obstruction to cancellation -/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open Local MvPolynomial Ring3

variable {E : Diff Gr} {h : ℤ}

theorem cusp : τ ^ 3 = I M ^ 2 := by rw [t_cube, map_pow]

/-- The order inequality rules out the sole residue class of the shift
in which the derivative of τ could have a nonzero constant term. -/
theorem kills (hd : LocNil E) (hh : Homogeneous E h) : Kills E := by
  have ord : 3 * hd.order τ = 2 * hd.order (I M) := by
    rw [← hd.order_pow (t_ne _), ← hd.order_pow (I_ne M_ne), cusp]
  have ht : E τ = 0 := by
    by_contra ht
    have ha : (E τ).a ≠ 0 := by
      intro ha
      apply ht
      apply hd.killed_of_dvd
      have hn := (E τ).normal
      rw [ha,map_zero,zero_add] at hn
      exact hn ▸ dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _)
    have hm : E (I M) ≠ 0 := by
      rw [ne_eq,← hd.zero_iff]
      have := hd.drop ht
      omega
    have h₀ := hom_mod_three (hh _ _ (pure_t _)).a ha
    have hp := hh _ _ (pure_incl _ hM)
    have h₁ : (E (I M)).a = 0 := by
      by_contra hn
      have := hom_mod_three hp.a hn
      omega
    have h₂ : (E (I M)).b = 0 := by
      by_contra hn
      have := hom_mod_three hp.b hn
      omega
    have hdv : τ ^ 2 ∣ E (I M) := by
      have hn := (E (I M)).normal
      rw [h₁,h₂,map_zero,zero_mul,add_zero,zero_add] at hn
      exact hn ▸ dvd_mul_left _ _
    have hl := hd.order_dvd hm hdv
    rw [hd.order_pow (t_ne _)] at hl
    change 2 * hd.order τ ≤ _ at hl
    have := hd.drop hm
    omega
  have hm : E (I M) = 0 := by
    rw [← hd.zero_iff]
    have := (hd.zero_iff _).mpr ht
    omega
  change E (I (x*V*W)) = 0 at hm; rw [map_mul I,map_mul I] at hm
  obtain ⟨hv,hw⟩ := hd.factors (mul_ne_zero (I_ne xn) (I_ne V_ne)) (I_ne W_ne) hm
  obtain ⟨hx,hv⟩ := hd.factors (I_ne xn) (I_ne V_ne) hv
  exact ⟨hx,hv,hw,ht⟩

def constants : Subalgebra ℂ Gr := Algebra.adjoin ℂ {I x, I V, I W, τ}

theorem const_mem {b : B} (hb : b ∈ (sub 0).range) : I b ∈ constants := by
  obtain ⟨b,rfl⟩ := hb
  change I (sub 0 b) ∈ constants
  have h (i) : I (sub 0 (X i)) ∈ constants := by
    fin_cases i
    · change I (sub 0 x) ∈ constants; rw [sub_x]; exact Algebra.subset_adjoin (by simp)
    · change I (sub 0 y) ∈ constants; rw [sub_y,map_zero]; exact constants.zero_mem
    · change I (sub 0 z) ∈ constants; rw [sub_z]; exact Algebra.subset_adjoin (by simp)
    · change I (sub 0 u) ∈ constants; rw [sub_u]; exact Algebra.subset_adjoin (by simp)
  induction b using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq,AlgHom.commutes,AlgHom.commutes]; exact constants.algebraMap_mem c
  | add _ _ h k => rw [map_add,map_add]; exact constants.add_mem h k
  | mul_X _ i k => rw [map_mul,map_mul]; exact constants.mul_mem k (h i)

theorem pure_kernel (hd : LocNil E) (hn : E ≠ 0) (hk : Kills E)
    {m : ℤ} {p : Gr} (hp : Pure m p) (he : E p = 0) : p ∈ constants := by
  have ht : τ ∈ constants := Algebra.subset_adjoin (by simp)
  have aux {a b : Gr} (hb : b ≠ 0) (ha : E (a*b) = 0) : E a = 0 := by
    by_cases h : a = 0
    · rw [h,map_zero]
    exact (hd.factors h hb ha).1
  have eq := p.normal
  rcases pure_cases hp with hc|hc|hc
  · rw [hc.1,hc.2,map_zero,zero_mul,zero_mul,add_zero,add_zero] at eq
    rw [← eq] at he ⊢
    exact const_mem (hk.base hd hn he)
  · rw [hc.1,hc.2,map_zero,zero_mul,zero_add,add_zero] at eq
    rw [← eq] at he ⊢
    exact constants.mul_mem (const_mem (hk.base hd hn (aux (t_ne _) he))) ht
  · rw [hc.1,hc.2,map_zero,zero_mul,zero_add,zero_add] at eq
    rw [← eq] at he ⊢
    exact constants.mul_mem (const_mem (hk.base hd hn (aux (pow_ne_zero _ (t_ne _)) he)))
      (constants.pow_mem ht 2)

theorem commute_proj (hh : Homogeneous E h) (m : ℤ) (p : Gr) :
    E (proj m p) = proj (m+h) (E p) := by
  induction p using graded_induction with
  | z => simp
  | a v w hv hw => rw [map_add,map_add,map_add,map_add,hv,hw]
  | hom i v hv =>
    by_cases he : m = i
    · subst m; rw [hv.same,(hh _ _ hv).same]
    rw [hv.off he,(hh _ _ hv).off (by omega),map_zero]

/-- Lemma on the cubic in the appendix. -/
theorem kernel (hd : LocNil E) (hn : E ≠ 0) (hh : Homogeneous E h) (p : Gr) :
    E p = 0 ↔ p ∈ constants := by
  have hk := kills hd hh
  constructor
  · intro he
    rw [← graded_sum p, finsum_eq_sum _ (proj_finite p)]
    exact constants.sum_mem fun i _ =>
      pure_kernel hd hn hk (pure_proj i p) (by rw [commute_proj hh,he,map_zero])
  · intro hp
    induction hp using Algebra.adjoin_induction with
    | mem a ha =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · exact hk.x
      · exact hk.V
      · exact hk.W
      · exact hk.t
    | algebraMap c => exact Derivation.map_algebraMap _ _
    | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | mul _ _ _ _ ha hb => rw [Diff.prod,ha,hb,zero_mul,mul_zero,add_zero]

theorem bound_scalar (r : B) (c : ℂ) : Bound 0 (algebraMap ℂ (Ring3 r) c) := by
  rw [← (incl r).commutes,algebraMap_eq]
  exact bounded_incl _ (Weight.below_hom (isWeightedHomogeneous_C _ _))

theorem constants_bound {p : Gr} (hp : p ∈ constants) : Bound 0 p := by
  induction hp using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl|rfl
    · exact (pure_incl _ hx).bound.mono (by decide)
    · exact (pure_incl _ hV).bound.mono (by decide)
    · exact (pure_incl _ hW).bound
    · exact (pure_t _).bound.mono (by decide)
  | algebraMap c => exact bound_scalar _ c
  | add _ _ _ _ ha hb => exact ha.add hb
  | mul _ _ _ _ ha hb => exact (product tg ha hb).1

theorem kernel_bound {D : Diff A} (hd : LocNil D) (hne : D ≠ 0)
    {p : A} (hp : D p = 0) : Bound 0 p := by
  by_cases h : p = 0
  · rw [h]; exact Bound.zero _
  obtain ⟨E,k,hE,hn,hh,hl⟩ := leading hd hne
  obtain ⟨m,hm,hm'⟩ := top h
  have hb := constants_bound ((kernel hE hn hh _).mp (hl _ _ hm hp))
  apply hm.mono
  by_contra! hpos
  exact hm' ((pure_proj _ _).same.symm.trans (hb.above hpos))

theorem not_polynomial : ¬ Nonempty (B ≃ₐ[ℂ] A) := by
  rintro ⟨j⟩
  have he (k : Fin 4) : Bound 0 (j (X k)) := by
    obtain ⟨l,hl⟩ : ∃ l : Fin 4, k ≠ l := by fin_cases k <;> decide
    obtain ⟨D,hd,hn,h⟩ := partial_at j l
    exact kernel_bound hd hn (h _ hl)
  have hall (p : A) : Bound 0 p := by
    obtain ⟨q,rfl⟩ := j.surjective p
    induction q using MvPolynomial.induction_on with
    | C c => rw [← algebraMap_eq,j.commutes]; exact bound_scalar _ _
    | add _ _ h k => rw [map_add]; exact h.add k
    | mul_X _ i h => rw [map_mul]; exact (product tf h (he i)).1
  exact Weight.high_out hz (by decide) zn (hall (incl f z)).a

end Torus.Cubic
