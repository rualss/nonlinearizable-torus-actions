module

public import KorasRussell.Quadrics.Transvection

/-! # Matrix operations on the closure of the attainable values -/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx.Evaluation

open Quadric

variable {k A D : Type*} [CommRing k] [CommRing A] [CommRing D]
  [Algebra k A] [Algebra k D] [TopologicalSpace D] [IsTopologicalRing D]
  {E : Evaluation k A D} {p : Frame D} {δ : A}

/-- A transvection may use the two scalar arguments and their unchanged
pairing with the matrix. The column may vary with the two scalars. -/
theorem Reach.transvection (h : E.Reach δ p)
    (a b : A → A → A) (a' b' : D → D → D)
    (hm : ∀ U : Subalgebra k A, ∀ u w : A, u ∈ U → w ∈ U → a u w ∈ U ∧ b u w ∈ U)
    (he : ∀ u w : A, E.f (a u w) = a' (E.f u) (E.f w) ∧ E.f (b u w) = b' (E.f u) (E.f w))
    (ha : Continuous (fun z : D × D => a' z.1 z.2))
    (hb : Continuous (fun z : D × D => b' z.1 z.2)) (c : D)
    (hc : ∀ U : Subalgebra k D, E.Fixed U → p.u ∈ U → p.w ∈ U →
      p.pairing (a' p.u p.w) (b' p.u p.w) ∈ U → c ∈ U) :
    E.Reach δ (p.twist (a' p.u p.w) (b' p.u p.w) c) := by
  let H := fun q : Frame A => fun U : Subalgebra k A =>
    q.u ∈ U ∧ q.w ∈ U ∧ q.pairing (a q.u q.w) (b q.u q.w) ∈ U
  let B := E.retained H
  have hc' : c ∈ E.allowed p B := by
    refine hc _ (E.fixed_allowed p H)
      (E.law p B Frame.continuous_u Frame.u (fun _ _ _ _ h => h.1) (fun _ => rfl))
      (E.law p B Frame.continuous_w Frame.w (fun _ _ _ _ h => h.2.1) (fun _ => rfl)) ?_
    have h₁ : Continuous (fun q : Frame D => a' q.u q.w) :=
      ha.comp (Frame.continuous_u.prodMk Frame.continuous_w)
    have h₂ : Continuous (fun q : Frame D => b' q.u q.w) :=
      hb.comp (Frame.continuous_u.prodMk Frame.continuous_w)
    refine E.law p B (f := fun q => q.pairing (a' q.u q.w) (b' q.u q.w))
      (Frame.continuous_pairing h₁ h₂ continuous_id)
      (fun q => q.pairing (a q.u q.w) (b q.u q.w)) (fun _ _ _ _ h => h.2.2) ?_
    intro q
    have H' := Frame.map_pairing E.f.toRingHom (a q.u q.w) (b q.u q.w) q
    exact H'.trans (by rw [show E.f.toRingHom (a q.u q.w) = _ from (he _ _).1,
      show E.f.toRingHom (b q.u q.w) = _ from (he _ _).2]; rfl)
  let move := fun (t : D) (q : Frame D) => q.twist (a' q.u q.w) (b' q.u q.w) t
  have hm' : Continuous (fun z : D × Frame D => move z.1 z.2) := by
    have hu := (Frame.continuous_u (R := D)).comp (continuous_snd (X := D))
    have hw := (Frame.continuous_w (R := D)).comp (continuous_snd (X := D))
    exact Frame.continuous_twist (ha.comp (hu.prodMk hw)) (hb.comp (hu.prodMk hw))
      continuous_fst continuous_snd
  apply h.modify hc' move hm'
  intro q hq hg r hr
  refine ⟨_, hq.twist (a q.u q.w) (b q.u q.w) r, ?_, ?_⟩
  · apply hg.of_recovery
    intro U ht hs hq'
    obtain ⟨ha', hb'⟩ := hm U q.u q.w hq'.u hq'.w
    have hr' : r ∈ U :=
      hr U ht hs ⟨hq'.u, hq'.w, by
        rw [← Frame.pairing_twist (a q.u q.w) (b q.u q.w) r q]
        unfold Frame.pairing
        exact U.sub_mem (U.add_mem (U.mul_mem hq'.v (U.pow_mem ha' _))
          (U.mul_mem (U.mul_mem (U.mul_mem (U.natCast_mem 2) hq'.d) ha') hb'))
          (U.mul_mem hq'.x (U.pow_mem hb' _))⟩
    simpa only [Frame.twist_inverse] using hq'.twist ha' hb' (U.neg_mem hr')
  · unfold value
    rw [Frame.map_twist, show E.f.toRingHom (a q.u q.w) = _ from (he _ _).1,
      show E.f.toRingHom (b q.u q.w) = _ from (he _ _).2]
    rfl

theorem Reach.lower (h : E.Reach δ p) (c : D)
    (hc : ∀ U : Subalgebra k D, E.Fixed U → p.x ∈ U → p.u ∈ U → p.w ∈ U → c ∈ U) :
    E.Reach δ (p.lower c) := by
  rw [Frame.lower_eq]
  refine h.transvection (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1)
    (fun U _ _ _ _ => ⟨U.zero_mem,U.one_mem⟩) (fun _ _ => ⟨map_zero _,map_one _⟩)
    continuous_const continuous_const (-c) ?_
  intro U hU hu hw hq
  simp only [Frame.pairing, zero_pow (by decide : 2 ≠ 0), one_pow, mul_zero,
    zero_add, sub_eq_add_neg, mul_one] at hq
  exact U.neg_mem (hc U hU (by simpa using U.neg_mem hq) hu hw)

theorem Reach.upper (h : E.Reach δ p) (c : D)
    (hc : ∀ U : Subalgebra k D, E.Fixed U → p.v ∈ U → p.u ∈ U → p.w ∈ U → c ∈ U) :
    E.Reach δ (p.upper c) := by
  rw [Frame.upper_eq]
  refine h.transvection (fun _ _ => 1) (fun _ _ => 0) (fun _ _ => 1) (fun _ _ => 0)
    (fun U _ _ _ _ => ⟨U.one_mem,U.zero_mem⟩) (fun _ _ => ⟨map_one _,map_zero _⟩)
    continuous_const continuous_const c ?_
  intro U hU hu hw hq
  exact hc U hU (by simpa [Frame.pairing] using hq) hu hw

theorem Reach.first (h : E.Reach δ p) (c : D)
    (hc : ∀ U : Subalgebra k D, E.Fixed U → p.u ∈ U → p.w ∈ U →
      p.pairing p.u p.w ∈ U → c ∈ U) :
    E.Reach δ (p.twist p.u p.w c) :=
  h.transvection (fun u _ => u) (fun _ w => w) (fun u _ => u) (fun _ w => w)
    (fun _ _ _ hu hw => ⟨hu, hw⟩) (fun _ _ => ⟨rfl,rfl⟩)
    continuous_fst continuous_snd c hc

theorem Reach.last (h : E.Reach δ p) (c : D)
    (hc : ∀ U : Subalgebra k D, E.Fixed U → c ∈ U) :
    E.Reach δ (p.twist p.u (-p.w) c) :=
  h.transvection (fun u _ => u) (fun _ w => -w) (fun u _ => u) (fun _ w => -w)
    (fun U _ _ hu hw => ⟨hu, U.neg_mem hw⟩) (fun _ _ => ⟨rfl,map_neg _ _⟩)
    continuous_fst continuous_snd.neg c (fun U hU _ _ _ => hc U hU)

end KorasRussell.Approx.Evaluation
