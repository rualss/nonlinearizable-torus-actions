module

public import KorasRussell.Transport.Poles

/-!
# Choosing both orders of the input perturbation

The derivatives of the invariant pairing form a unimodular row in the
smaller algebra. The first coefficient of the pairing is prescribed to
be Y. Later, the same row controls the change of its second coefficient.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

def Patch.D₁ (p : Patch R) (b : R) := b^2 * (2*p.v-1) - 2*b*p.z
def Patch.D₂ (p : Patch R) (b : R) := 2*b*p.x + 2*b^2*p.z

theorem Patch.row_x (p : Patch R) (b : R) :
    p.D₁ b*p.x + p.D₂ b*p.z = -(b^2)*p.x := by
  unfold D₁ D₂
  linear_combination 2*b^2*p.xv

theorem Patch.bezout (p : Patch R) {b bi c : R} (hb : b*bi=1) (hc : 2*c=1) :
    IsCoprime (p.D₁ b) (p.D₂ b) := by
  let I := Ideal.span {p.D₁ b, p.D₂ b}
  have h₁ : p.D₁ b ∈ I := Ideal.subset_span (by simp)
  have h₂ : p.D₂ b ∈ I := Ideal.subset_span (by simp)
  have hx : p.x ∈ I := by
    have H := I.add_mem (I.mul_mem_right p.x h₁) (I.mul_mem_right p.z h₂)
    rw [row_x] at H
    have h := I.mul_mem_left (-bi^2) H
    rwa [← mul_assoc, neg_mul_neg, ← mul_pow, mul_comm bi, hb, one_pow, one_mul] at h
  have hz : p.z ∈ I := by
    have H := I.sub_mem h₂ (I.mul_mem_left (2*b) hx)
    rw [D₂,add_sub_cancel_left] at H
    have h := I.mul_mem_left (c*bi^2) H
    rwa [← mul_assoc, mul_mul_mul_comm c _ 2, ← mul_pow, mul_comm c, hc, mul_comm bi b,
      hb, one_pow, one_mul, one_mul] at h
  have hv : 2*p.v-1 ∈ I := by
    have H := I.add_mem h₁ (I.mul_mem_left (2*b) hz)
    rw [D₁,sub_add_cancel] at H
    have h := I.mul_mem_left (bi^2) H
    rwa [← mul_assoc, ← mul_pow, mul_comm bi b, hb, one_pow, one_mul] at h
  have H := I.add_mem (I.mul_mem_left (3-2*p.v) hv)
    (I.mul_mem_left 4 (I.mul_mem_right p.j hx))
  rw [p.xj, show (3-2*p.v)*(2*p.v-1)+4*(p.v-1)^2=1 by ring] at H
  exact Ideal.mem_span_pair.mp H

variable {p : Surface R} {L : Subalgebra k R} {b bi i : R}

/-- The two row entries have a Bézout identity with coefficients in L,
without using Y. -/
theorem Contains.solve (h : Contains L p) (hb : b*bi=1) (hi : 2*i=1)
    (hB : b ∈ L) (hI : bi ∈ L) (h₂ : i ∈ L) {a : R} (ha : a ∈ L) :
    ∃ r ∈ L, ∃ s ∈ L, p.patch.D₁ b*r + p.patch.D₂ b*s = a := by
  let P := p.patch
  let q : Patch L := ⟨⟨P.x,h.x⟩,⟨P.z,h.z⟩,⟨P.v,h.v⟩,⟨P.h,h.h⟩,⟨P.j,h.j⟩,
    Subtype.ext P.xv,Subtype.ext P.xh,Subtype.ext P.xj,Subtype.ext P.zh,Subtype.ext P.zj,
    Subtype.ext P.vj⟩
  obtain ⟨u,v,hv⟩ := q.bezout (b := ⟨b,hB⟩) (bi := ⟨bi,hI⟩) (c := ⟨i,h₂⟩)
    (Subtype.ext hb) (Subtype.ext hi)
  have he : u.val*p.patch.D₁ b + v.val*p.patch.D₂ b = 1 :=
    congrArg (fun z : L => (z:R)) hv
  exact ⟨_, L.mul_mem u.property ha, _, L.mul_mem v.property ha, by linear_combination a*he⟩

theorem Contains.choose_slope (h : Contains L p) (hb : b*bi=1) (hi : 2*i=1)
    (hB : b ∈ L) (hI : bi ∈ L) (h₂ : i ∈ L) :
    ∃ a ∈ L, ∃ z ∈ L, p.patch.D₁ b * (p.y*bi^2+a) + p.patch.D₂ b * z = p.y := by
  have hx : -2*p.patch.j + 2*bi*p.patch.h ∈ L :=
    L.add_mem (L.mul_mem (L.neg_mem (L.natCast_mem 2)) h.j)
      (L.mul_mem (L.mul_mem (L.natCast_mem 2) hI) h.h)
  obtain ⟨a,ha,z,hz,he⟩ := h.solve hb hi hB hI h₂ hx
  refine ⟨a,ha,z,hz,?_⟩
  have hd : p.patch.D₁ b*(p.y*bi^2) = p.y+2*p.patch.j-2*bi*p.patch.h := by
    simp only [Patch.D₁,Surface.patch]
    linear_combination ((b*bi+1)*p.y*(1+2*p.x*p.y)-2*bi*p.z*p.y)*hb
  linear_combination he+hd

end KorasRussell.Stable
