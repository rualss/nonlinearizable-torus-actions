module

public import KorasRussell.Transport.Shear

/-! # The last transvection, the central value and the retained scalars -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Polynomial Jet Quadric Approx

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  {p : Surface R} {L : Subalgebra k R} {t s : R} {P : Powers}

def rescale (c : R) (q : Frame R) : Frame R :=
  ⟨c*q.d,c*q.x,c*q.v,q.u,q.w⟩

theorem rescale_lower (a f : R) (q : Frame R) :
    rescale a (q.lower f) = (rescale a q).lower f := by
  ext <;> simp only [rescale, Frame.lower] <;> ring

theorem rescale_centre (p : Patch R) {A ai b c : R} (ha : A*ai=1) (hac : A*c=b^2) :
    rescale ai (p.N A b 0) = p.target c := by
  ext <;> simp only [rescale, Patch.N, Patch.target, ← hac]
  · linear_combination (p.z-c*p.h)*ha
  · linear_combination (p.x-c*p.v)*ha
  · linear_combination (p.v-c*p.j)*ha

theorem rescale_map {S : Type*} [CommRing S] (f : R →+* S) (a : R) (q : Frame R) :
    (rescale a q).map f = rescale (f a) (q.map f) := by
  ext <;> simp [rescale,Frame.map]

namespace Input

variable (I : Input L p P t s)

/-- Affine replacement of the first scalar over the unchanged upper entry. -/
def scalar := (C (t^P.m)*I.u-I.matrix.x)*C ((s^P.e)^2)

def finalMatrix (f : R[X]) :=
  rescale (C (s^P.m)) ((I.matrix.lower f).twist I.w (-I.scalar) (-C (s^P.e)))

def result (f : R[X]) : Frame R[X] :=
  {I.finalMatrix f with u := I.w, w := I.scalar}

theorem head_scalar (h : t*s=1) :
    eval 0 I.scalar = p.patch.v+p.patch.shear (t^P.e) (s^P.e)*p.z := by
  have he : eval 0 I.matrix.x = (p.patch.N (t^P.m) (t^P.e) p.patch.v).x :=
    congrArg Frame.x (I.head_matrix h)
  rw [scalar,eval_mul,eval_C,eval_sub,eval_mul,eval_C,u,head_path,he]
  exact (p.patch.affine (t^P.m) _ _ (powers_unit h _)).1

theorem head_final (h : t*s=1) {f : R[X]}
    (hf : eval 0 f = p.patch.shear (t^P.e) (s^P.e)) :
    (I.finalMatrix f).map (evalRingHom 0) = p.patch.output P t s := by
  have he (q : Frame R[X]) : (q.lower f).map (evalRingHom 0) =
      (q.map (evalRingHom 0)).lower (eval 0 f) := by
    ext <;> simp [Frame.map,Frame.lower,eval_ofNat]
  rw [finalMatrix, rescale_map, Frame.map_twist, he, I.head_matrix h]
  simp only [coe_evalRingHom,eval_C,eval_neg,hf,w,head_path,I.head_scalar h]
  rw [show p.z = p.patch.z from rfl, p.patch.last_shift _ _ _ _ (powers_unit h P.e), rescale_lower,
    rescale_centre _ (powers_unit h P.m) (P.ac t)]
  rfl

theorem head_result (h : t*s=1) {f : R[X]}
    (hf : eval 0 f = p.patch.shear (t^P.e) (s^P.e)) :
    (I.result f).map (evalRingHom 0) =
      {p.patch.output P t s with u := p.z, w := p.patch.multiplier (t^P.e) (s^P.e)*p.patch.v} := by
  have hh := I.head_final h hf
  ext
  · have hh' := congrArg Frame.d hh
    exact hh'
  · have hh' := congrArg Frame.x hh
    exact hh'
  · have hh' := congrArg Frame.v hh
    exact hh'
  · exact head_path _ _ _
  · exact (I.head_scalar h).trans (p.patch.affine (t^P.m) _ _ (powers_unit h _)).2

theorem control_scalar (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L) :
    Controlled L p I.scalar :=
  (((Controlled.const hp (L.pow_mem ht _)).mul (I.control_u hp hs)).sub
    (I.control_matrix hp ht hs).x).mul (Controlled.const hp (L.pow_mem (L.pow_mem hs _) _))

theorem control_result (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L)
    {f : R[X]} (hf : Controlled L p f) :
    MatrixControl L p (I.result f) := by
  have h := ((I.control_matrix hp ht hs).lower hp hf).twist hp (I.control_w hp)
    (I.control_scalar hp ht hs).neg (Controlled.const hp (L.pow_mem hs P.e)).neg
  have hm := Controlled.const hp (L.pow_mem hs P.m)
  exact ⟨hm.mul h.d,hm.mul h.x,hm.mul h.v⟩

end Input
end KorasRussell.Stable
