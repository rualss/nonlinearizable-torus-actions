module

public import KorasRussell.Approximation.Scalars

/-!
# Transvections of a traceless matrix

For the column `(a,-b)` the rank-one nilpotent has rows
`(ab,a²)` and `(-b²,-ab)`. Conjugation by the identity plus a multiple
of this nilpotent fixes the alternating pairing of the column with its
image. This permits a coefficient depending on that pairing.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Quadric.Frame

variable {R S : Type*} [CommRing R] [CommRing S]

def pairing (a b : R) (p : Frame R) := p.v*a^2 + 2*p.d*a*b - p.x*b^2

def twist (a b c : R) (p : Frame R) : Frame R :=
  let r := pairing a b p
  ⟨p.d + c*(a^2*p.v + b^2*p.x) - c^2*a*b*r,
   p.x + 2*c*a*(b*p.x - a*p.d) - c^2*a^2*r,
   p.v - 2*c*b*(a*p.v + b*p.d) + c^2*b^2*r, p.u, p.w⟩

@[simp] theorem pairing_twist (a b c : R) (p : Frame R) :
    pairing a b (p.twist a b c) = pairing a b p := by
  simp only [twist, pairing]
  ring

theorem twist_inverse (a b c : R) (p : Frame R) :
    (p.twist a b c).twist a b (-c) = p := by
  conv_lhs => unfold twist
  simp only [pairing]
  ext <;> simp only <;> ring

theorem Quad.twist {p : Frame R} {δ : R} (h : p.Quad δ) (a b c : R) :
    (p.twist a b c).Quad δ := by
  unfold Quad at *
  simp only [Frame.twist, pairing]
  linear_combination h

theorem Inside.twist {k : Type*} [CommRing k] [Algebra k R]
    {p : Frame R} {U : Subalgebra k R} (hp : p.Inside U)
    {a b c : R} (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) :
    (p.twist a b c).Inside U := by
  obtain ⟨hd,hx,hv,hu,hw⟩ := hp
  constructor <;> simp only [Frame.twist, pairing]
  all_goals
    repeat' first
      | assumption
      | exact U.natCast_mem 2
      | apply U.add_mem
      | apply U.mul_mem
      | apply U.sub_mem
      | apply U.pow_mem

theorem map_pairing (f : R →+* S) (a b : R) (p : Frame R) :
    f (pairing a b p) = pairing (f a) (f b) (p.map f) := by
  simp [pairing, Frame.map, map_ofNat]

theorem map_twist (f : R →+* S) (a b c : R) (p : Frame R) :
    (p.twist a b c).map f = (p.map f).twist (f a) (f b) (f c) := by
  ext <;> simp [twist, Frame.map, pairing, map_ofNat]

def lower (c : R) (p : Frame R) : Frame R :=
  ⟨p.d-c*p.x, p.x, p.v + 2*c*p.d - c^2*p.x, p.u, p.w⟩

def upper (c : R) (p : Frame R) : Frame R :=
  ⟨p.d+c*p.v, p.x - 2*c*p.d - c^2*p.v, p.v, p.u, p.w⟩

theorem lower_eq (c : R) (p : Frame R) : p.lower c = p.twist 0 1 (-c) := by
  ext <;> simp [lower, twist, pairing] <;> ring

theorem upper_eq (c : R) (p : Frame R) : p.upper c = p.twist 1 0 c := by
  ext <;> simp [upper, twist, pairing]
  ring

theorem lower_inverse (c : R) (p : Frame R) : (p.lower c).lower (-c) = p := by
  rw [lower_eq, lower_eq, twist_inverse]

theorem upper_inverse (c : R) (p : Frame R) : (p.upper c).upper (-c) = p := by
  rw [upper_eq, upper_eq, twist_inverse]

variable [TopologicalSpace R] [IsTopologicalRing R]

@[fun_prop] theorem continuous_pairing {X : Type*} [TopologicalSpace X]
    {a b : X → R} {p : X → Frame R} (ha : Continuous a) (hb : Continuous b)
    (hp : Continuous p) : Continuous (fun x => pairing (a x) (b x) (p x)) := by
  unfold pairing
  fun_prop

@[fun_prop] theorem continuous_twist {X : Type*} [TopologicalSpace X]
    {a b c : X → R} {p : X → Frame R} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hp : Continuous p) :
    Continuous (fun x => twist (a x) (b x) (c x) (p x)) := by
  simp only [twist]
  fun_prop

end KorasRussell.Quadric.Frame
