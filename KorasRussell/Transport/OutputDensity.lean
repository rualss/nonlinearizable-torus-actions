module

public import KorasRussell.Transport.Recover

/-!
# Density from the output matrix and Z

The conductor multiplier is determined by the unchanged upper-right
entry and the observed scalar. Recovery of V gives the whole smaller
ring and an equation with derivative arbitrarily close to one.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx Quadric

variable {R : Type*} [CommRing R]

def Patch.out (p : Patch R) (b bi c : R) : Frame R :=
  (p.target c).lower (p.shear b bi)

def Patch.conductor (p : Patch R) (b bi c : R) : R :=
  c + p.multiplier b bi * (p.target c).x

def Patch.slope (p : Patch R) (c : R) : R := 2*c*p.v+(p.target c).x

variable {k : Type*} [Field k] [Algebra k R]
  {M : Parameter k R} {p : Patch R} {A b bi c ci : R} {S : Subalgebra k R}

theorem output_generate (hp : IntegralPatch M p)
    (ht : M.t ∈ S) (hs : M.s ∈ S) (hb : b ∈ S) (hi : bi ∈ S) (hc : c ∈ S)
    (hj : ci ∈ S) (hci : c*ci=1) (hd : (p.out b bi c).d ∈ S)
    (hu : (p.out b bi c).x ∈ S) (hw : (p.out b bi c).v ∈ S)
    (hz : p.z ∈ S) (hv : p.v ∈ S) : ∀ r : R, r ∈ S := by
  change (p.target c).x ∈ S at hu
  let f := p.shear b bi
  have hf : f ∈ S :=
    S.mul_mem (S.mul_mem (S.sub_mem hz (S.mul_mem (S.natCast_mem 2) hb)) (S.pow_mem hi _)) hv
  have hx : p.x ∈ S := by
    have H := S.add_mem (show p.x-c*p.v ∈ S from hu) (S.mul_mem hc hv)
    rwa [sub_add_cancel] at H
  have hD : (p.target c).d ∈ S := by
    have H := S.add_mem (show (p.target c).d-f*(p.target c).x ∈ S from hd)
      (S.mul_mem hf hu)
    rwa [sub_add_cancel] at H
  have hW : (p.target c).v ∈ S := by
    have H := S.add_mem (show (p.target c).v+2*f*(p.target c).d-f^2*(p.target c).x ∈ S from hw)
      (S.mul_mem (S.pow_mem hf 2) hu)
    rw [sub_add_cancel] at H
    simpa only [add_sub_cancel_right] using
      S.sub_mem H (S.mul_mem (S.mul_mem (show (2:R) ∈ S from S.natCast_mem 2) hf) hD)
  have recover {x y : R} (h : x ∈ S) (h' : x-c*y ∈ S) : y ∈ S := by
    have H := S.mul_mem hj (S.sub_mem h h')
    rwa [sub_sub_cancel, ← mul_assoc, mul_comm ci, hci, one_mul] at H
  exact hp.full S ht hs hx hz hv (recover hz hD) (recover hv hW)

theorem output_density [CharZero k] [TopologicalSpace R]
    (hM : M.Compatible) (hp : IntegralPatch M p)
    (hA : A ∈ M.ball 1) (hc : c ∈ M.ball 1)
    (hb : b*bi=1) (hci : c*ci=1) (ha : A*c=b^2)
    (hS : IsClosed (S : Set R)) (ht : M.t ∈ S) (hs : M.s ∈ S)
    (hAS : A ∈ S) (hbS : b ∈ S) (hiS : bi ∈ S) (hcS : c ∈ S) (hciS : ci ∈ S)
    (hd : (p.out b bi c).d ∈ S) (hu : (p.out b bi c).x ∈ S)
    (hw : (p.out b bi c).v ∈ S) (hz : p.z ∈ S) :
    (∀ a : R, a ∈ S) ∧ GoodPair M (p.conductor b bi c) (p.slope c) := by
  let E := p.conductor b bi c
  let π := Ideal.Quotient.mkₐ k (Ideal.span {E})
  have hg : p.multiplier b bi ∈ S :=
    S.mul_mem (S.pow_mem (S.sub_mem hz hbS) _) (S.pow_mem hiS _)
  have he : E ∈ S := S.add_mem hcS (S.mul_mem hg hu)
  have heV : E*p.v ∈ S := by
    have H : E*p.v + (p.out b bi c).d * p.z = 0 := p.linear_relation b bi c hb
    rw [eq_neg_of_add_eq_zero_left H]
    exact S.neg_mem (S.mul_mem hd hz)
  have hcon : ∀ r : R, E*r ∈ S := by
    refine quadratic_conductor ?_ ?_ hu (S.pow_mem hz 2) (p.quadratic c) he heV
    · intro U hU hV
      exact output_generate hp (hU ht) (hU hs) (hU hbS) (hU hiS) (hU hcS) (hU hciS)
        hci (hU hd) (hU hu) (hU hw) (hU hz) hV
    · intro z h
      have H := S.mul_mem hciS h
      rwa [← mul_assoc, mul_comm ci, hci, one_mul] at H
  have hker (r : R) (h : π r = 0) : E ∣ r :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hk (r : R) (h : π r = 0) : r ∈ S := by
    obtain ⟨z,rfl⟩ := hker r h
    exact hcon z
  obtain ⟨hV,hgood⟩ := output_recover hM hp hA hc hb hci ha hS hAS hcS hciS hu hz hg
    π (Ideal.Quotient.mkₐ_surjective _ _) hk
    (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))) hker
  exact ⟨output_generate hp ht hs hbS hiS hcS hciS hci hd hu hw hz hV,hgood⟩

end KorasRussell.Stable
