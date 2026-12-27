module

public import KorasRussell.Transport.Last

/-!
# Cancellation in the first variation

Only the upper-right variation is needed. The last transvection changes
it by an element of the smaller algebra, since every extra term has a
factor given by the observed scalar. This bypasses an explicit computation
of the residue of the first transvection.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet Quadric Approx

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  {p : Surface R} {L : Subalgebra k R} {t s : R} {P : Powers}

theorem MatrixControl.pair {q : Frame R[X]} {a b : R[X]}
    (hq : MatrixControl L p q) (h : Contains L p)
    (ha : Controlled L p a) (hb : Controlled L p b) :
    Controlled L p (q.pairing a b) :=
  ((hq.v.mul ha.sq).add ((((Controlled.two h).mul hq.d).mul ha).mul hb)).sub (hq.x.mul hb.sq)

theorem MatrixControl.upper_error {q : Frame R[X]} {a b c : R[X]}
    (hq : MatrixControl L p q) (h : Contains L p)
    (ha : Controlled L p a) (hb : Controlled L p b) (hc : Controlled L p c)
    (he : eval 0 a = p.z) (hda : dot a ∈ L) :
    dot (q.twist a b c).x - dot q.x ∈ L := by
  let r := 2*c*(b*q.x-a*q.d)-c^2*a*q.pairing a b
  have hr : Controlled L p r :=
    (((Controlled.two h).mul hc).mul ((hb.mul hq.x).sub (ha.mul hq.d))).sub
      ((hc.sq.mul ha).mul (hq.pair h ha hb))
  have hi : (q.twist a b c).x = q.x + a*r := by
    simp only [Frame.twist,r]
    ring
  rw [hi, dot_add, add_sub_cancel_left, dot_mul, he]
  exact L.add_mem hr.slope.z (L.mul_mem hda hr.value)

theorem Simple.multiplier {a b bi : R} (ha : Simple L p a)
    (h : Contains L p) (hbi : bi ∈ L) (hb : b*bi=1) :
    (p.patch.multiplier b bi - 1)*a ∈ L := by
  have he : p.patch.multiplier b bi - 1 = (p.z*bi^2-2*bi)*p.z := by
    unfold Patch.multiplier
    rw [show p.patch.z = p.z from rfl]
    linear_combination (b*bi+1-2*p.z*bi)*hb
  rw [he,mul_assoc]
  exact L.mul_mem (L.sub_mem (L.mul_mem h.z (L.pow_mem hbi _))
    (L.mul_mem (L.natCast_mem 2) hbi)) ha.z

theorem Simple.conductor {a b bi c : R} (ha : Simple L p a)
    (h : Contains L p) (hbi : bi ∈ L) (hb : b*bi=1) (hc : c ∈ L) :
    p.patch.conductor b bi c * a ∈ L := by
  have hx : (p.patch.target c).x ∈ L := L.sub_mem h.x (L.mul_mem hc h.v)
  have he : p.patch.conductor b bi c * a = p.x*a - c*((p.patch.v-1)*a) +
      (p.patch.target c).x*((p.patch.multiplier b bi-1)*a) := by
    simp only [Patch.conductor,Patch.target,show p.patch.x = p.x from rfl]
    ring
  rw [he]
  exact L.add_mem (L.sub_mem ha.x (L.mul_mem hc ha.v)) (L.mul_mem hx (ha.multiplier h hbi hb))

namespace Input

variable (I : Input L p P t s)

theorem upper_variation (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L)
    {f : R[X]} (hf : Controlled L p f) :
    dot (I.result f).x - s^P.m * dot I.matrix.x ∈ L := by
  have hh := ((I.control_matrix hp ht hs).lower hp hf).upper_error hp (I.control_w hp)
    (I.control_scalar hp ht hs).neg (Controlled.const hp (L.pow_mem hs P.e)).neg
    (head_path _ _ _) (by rw [w,dot_path]; exact I.hz)
  simp only [result, finalMatrix, rescale, dot_C_mul]
  rw [← mul_sub]
  exact L.mul_mem (L.pow_mem hs P.m) hh

/-- After subtracting the first-order prediction from the other
entries, the missing function remains with a known invertible coefficient. -/
theorem release (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L)
    {f : R[X]} (hf : Controlled L p f) :
    dot I.scalar + s^P.j * dot (I.result f).x - t^P.m*(s^P.e)^4*p.y ∈ L := by
  have h := I.upper_variation hp ht hs hf
  have he : dot I.scalar = (t^P.m*(p.y*(s^P.e)^2+I.a)-dot I.matrix.x)*(s^P.e)^2 := by
    rw [scalar, dot_mul_C, dot_sub,dot_C_mul,u,dot_path]
    rfl
  rw [he, show (t^P.m*(p.y*(s^P.e)^2+I.a)-dot I.matrix.x)*(s^P.e)^2 +
      s^P.j * dot (I.result f).x - t^P.m*(s^P.e)^4*p.y =
      t^P.m*(s^P.e)^2*I.a + s^P.j*(dot (I.result f).x - s^P.m*dot I.matrix.x) by
        linear_combination dot I.matrix.x * (P.ac s)]
  exact L.add_mem (L.mul_mem (L.mul_mem (L.pow_mem ht _) (L.pow_mem (L.pow_mem hs _) _)) I.ha)
    (L.mul_mem (L.pow_mem hs _) h)

end Input
end KorasRussell.Stable
