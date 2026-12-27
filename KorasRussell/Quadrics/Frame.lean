module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Five coordinates over a punctured line

We use the entries of a traceless matrix and two scalar coordinates.
Generation is tested in every subalgebra containing the parameter and
its inverse. This lets us verify reversible polynomial operations without
assuming any presentation of the ambient algebra.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Quadric

/-- The traceless matrix has rows `(d,x)` and `(v,-d)`.
The scalar coordinates are `u,w`. -/
@[ext] structure Frame (R : Type*) where
  d : R
  x : R
  v : R
  u : R
  w : R

namespace Frame

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

def map (f : R →+* S) (p : Frame R) : Frame S :=
  ⟨f p.d, f p.x, f p.v, f p.u, f p.w⟩

@[simp] theorem map_id (p : Frame R) : p.map (RingHom.id _) = p := rfl
@[simp] theorem map_map (f : R →+* S) (g : S →+* T) (p : Frame R) :
    (p.map f).map g = p.map (g.comp f) := rfl

/-- Equation of the quadric. -/
def Quad (p : Frame R) (δ : R) : Prop := p.d^2 + p.x*p.v = -δ

/-- Equation in the hypersurface presentation. In this use `d=z` and `v=y`. -/
def Russell (p : Frame R) (δ : R) : Prop := p.x + p.x^2*p.v + p.d^2 = -δ

theorem Quad.map {p : Frame R} {δ : R} (h : p.Quad δ) (f : R →+* S) :
    (p.map f).Quad (f δ) := by
  simpa only [Quad, Frame.map, map_pow, map_add, map_mul, map_neg] using congrArg f h

theorem Russell.map {p : Frame R} {δ : R} (h : p.Russell δ) (f : R →+* S) :
    (p.map f).Russell (f δ) := by
  simpa only [Russell, Frame.map, map_pow, map_add, map_mul, map_neg] using congrArg f h

variable {k : Type*} [CommRing k] [Algebra k R]

/-- All five functions belong to the indicated subalgebra. -/
structure Inside (p : Frame R) (U : Subalgebra k R) : Prop where
  d : p.d ∈ U
  x : p.x ∈ U
  v : p.v ∈ U
  u : p.u ∈ U
  w : p.w ∈ U

/-- The five functions generate the ambient algebra over the punctured line. -/
def Generates (k : Type*) [CommRing k] [Algebra k R] (p : Frame R) (t s : R) : Prop :=
  ∀ U : Subalgebra k R, t ∈ U → s ∈ U → p.Inside U → ∀ r : R, r ∈ U

variable {p q : Frame R} {t s : R}

theorem Generates.of_recovery (hp : p.Generates k t s)
    (h : ∀ U : Subalgebra k R, t ∈ U → s ∈ U → q.Inside U → p.Inside U) :
    q.Generates k t s :=
  fun U ht hs hq => hp U ht hs (h U ht hs hq)

theorem Generates.map_surjective [Algebra k S] (hp : p.Generates k t s)
    (f : R →ₐ[k] S) (hf : Function.Surjective f) :
    (p.map f.toRingHom).Generates k (f t) (f s) := by
  intro U ht hs hq y
  obtain ⟨a, rfl⟩ := hf y
  exact hp (U.comap f) ht hs ⟨hq.d, hq.x, hq.v, hq.u, hq.w⟩ a

theorem Generates.scale_pair (hp : p.Generates k t s) (ht : t*s = 1) (l : ℕ) :
    ({p with u := t^l*p.u, w := t^l*p.w} : Frame R).Generates k t s := by
  refine hp.of_recovery fun U _ hs hq => ⟨hq.d, hq.x, hq.v, ?_, ?_⟩
  · have hh : s^l * (t^l*p.u) ∈ U := U.mul_mem (U.pow_mem hs _) hq.u
    rwa [← mul_assoc, ← mul_pow, mul_comm s, ht, one_pow, one_mul] at hh
  · have hh : s^l * (t^l*p.w) ∈ U := U.mul_mem (U.pow_mem hs _) hq.w
    rwa [← mul_assoc, ← mul_pow, mul_comm s, ht, one_pow, one_mul] at hh

end Frame
end KorasRussell.Quadric
