module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Symmetric polynomial shears

The variables of a triple are ordered as `y, z, t`. The forward half of the
transformation consists of three shears on each of two coordinate pairs.
Composing it with the inverse half at the opposite parameter gives a
polynomial inverse simply by changing the sign of the parameter.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Cylinders

variable {R S U : Type*} [CommRing R] [CommRing S] [CommRing U]

/-- Three independent coordinates used in the change of variables. -/
@[ext] structure Point (R : Type*) where
  y : R
  z : R
  t : R

def Point.map (f : R →+* S) (P : Point R) : Point S := ⟨f P.y, f P.z, f P.t⟩

@[simp] theorem Point.map_map (f : R →+* S) (g : S →+* U) (P : Point R) :
    (P.map f).map g = P.map (g.comp f) := rfl

@[simp] theorem Point.map_id (P : Point R) : P.map (RingHom.id _) = P := rfl

def plus (u : R) (P : R × R) : R × R :=
  (P.1 + u * (P.1 + P.2)^2, P.2 - u * (P.1 + P.2)^2)

def minus (u : R) (P : R × R) : R × R :=
  (P.1 + u * (P.1 - P.2)^2, P.2 + u * (P.1 - P.2)^2)

def vertical (u : R) (P : R × R) : R × R :=
  (P.1 - 2 * u * P.2^2, P.2)

private theorem plus_inv (u : R) (P : R × R) : plus (-u) (plus u P) = P := by
  ext <;> simp only [plus] <;> ring

private theorem minus_inv (u : R) (P : R × R) : minus (-u) (minus u P) = P := by
  ext <;> simp only [minus] <;> ring

private theorem vertical_inv (u : R) (P : R × R) :
    vertical (-u) (vertical u P) = P := by
  ext <;> simp only [vertical]
  ring

def pair (u : R) (P : R × R) : R × R :=
  vertical u (minus u (plus u P))

def unpair (u : R) (P : R × R) : R × R :=
  plus (-u) (minus (-u) (vertical (-u) P))

private theorem unpair_pair (u : R) (P : R × R) : unpair u (pair u P) = P := by
  rw [unpair, pair, vertical_inv, minus_inv, plus_inv]

private theorem pair_unpair (u : R) (P : R × R) : pair u (unpair u P) = P := by
  have hp (Q : R × R) : plus u (plus (-u) Q) = Q := by
    simpa only [neg_neg] using plus_inv (-u) Q
  have hm (Q : R × R) : minus u (minus (-u) Q) = Q := by
    simpa only [neg_neg] using minus_inv (-u) Q
  rw [pair, unpair, hp, hm]
  simpa only [neg_neg] using vertical_inv (-u) P

def onZ (f : R × R → R × R) (P : Point R) : Point R :=
  ⟨(f (P.y, P.z)).1, (f (P.y, P.z)).2, P.t⟩

def onT (f : R × R → R × R) (P : Point R) : Point R :=
  ⟨(f (P.y, P.t)).1, P.z, (f (P.y, P.t)).2⟩

omit [CommRing R] in
private theorem onZ_inv {f g : R × R → R × R} (h : ∀ Q, f (g Q) = Q)
    (P : Point R) : onZ f (onZ g P) = P := by
  simp only [onZ, Prod.mk.eta, h]

omit [CommRing R] in
private theorem onT_inv {f g : R × R → R × R} (h : ∀ Q, f (g Q) = Q)
    (P : Point R) : onT f (onT g P) = P := by
  simp only [onT, Prod.mk.eta, h]

/-- First the (y,z) shears, then the (y,t) shears. -/
def forward (a b v : R) (P : Point R) : Point R :=
  onT (pair (b * v)) (onZ (pair (a * v)) P)

/-- Undo all six shears in reverse order. -/
def backward (a b v : R) (P : Point R) : Point R :=
  onZ (unpair (a * v)) (onT (unpair (b * v)) P)

theorem forward_backward (a b v : R) (P : Point R) :
    forward a b v (backward a b v P) = P := by
  rw [forward, backward, onZ_inv (pair_unpair _), onT_inv (pair_unpair _)]

theorem backward_forward (a b v : R) (P : Point R) :
    backward a b v (forward a b v P) = P := by
  rw [backward, forward, onT_inv (unpair_pair _), onZ_inv (unpair_pair _)]

theorem forward_zero (a b : R) (P : Point R) : forward a b 0 P = P := by
  simp [forward, onZ, onT, pair, vertical, minus, plus]

theorem map_forward (f : R →+* S) (a b v : R) (P : Point R) :
    (forward a b v P).map f = forward (f a) (f b) (f v) (P.map f) := by
  simp only [Point.map, forward, onZ, onT, pair, vertical, minus, plus,
    map_add, map_sub, map_mul, map_pow, map_ofNat]

/-- The symmetric change of variables. -/
def step (a b v : R) (P : Point R) : Point R :=
  backward a b (-v) (forward a b v P)

theorem forward_step (a b v : R) (P : Point R) :
    forward a b (-v) (step a b v P) = forward a b v P :=
  forward_backward _ _ _ _

theorem step_inv (a b v : R) (P : Point R) :
    step a b (-v) (step a b v P) = P := by
  rw [step, neg_neg, forward_step, backward_forward]

theorem map_step (f : R →+* S) (a b v : R) (P : Point R) :
    (step a b v P).map f = step (f a) (f b) (f v) (P.map f) := by
  have h := congrArg (Point.map f) (forward_step a b v P)
  rw [map_forward, map_neg, map_forward] at h
  conv => rhs; rw [step, ← h, backward_forward]

theorem step_zero (a b : R) (P : Point R) : step a b 0 P = P := by
  simpa only [neg_zero, forward_zero] using forward_step a b 0 P

private theorem mul_sq_shift {u : R} (hu : u^2 = 0) (c w : R) :
    u * (c + u * w)^2 = u * c^2 := by
  linear_combination (2 * c * w + u * w^2) * hu

private theorem pair_jet {u : R} (hu : u^2 = 0) (y z : R) :
    pair u (y, z) = (y + 2 * u * y^2, z * (1 - 4 * u * y)) := by
  let w := (y + z)^2
  have h₁ : u * (y + u*w - (z - u*w))^2 = u * (y - z)^2 := by
    rw [show y + u*w - (z - u*w) = y - z + u * (2*w) by ring, mul_sq_shift hu]
  have h₂ : u * (z - u*w + u * (y - z)^2)^2 = u * z^2 := by
    rw [show z - u*w + u * (y - z)^2 = z + u * ((y-z)^2 - w) by ring, mul_sq_shift hu]
  dsimp only [w] at h₁ h₂
  simp only [pair, vertical, minus, plus, h₁, mul_assoc (2 : R), h₂]
  ext <;> ring

private theorem pow_one_sub {u : R} (hu : u^2 = 0) (n : ℕ) :
    (1-u)^n = 1 - n*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    linear_combination (n : R) * hu

/-- The part of the defining equation independent of x and y. -/
def cusp (p q : ℕ) (P : Point R) : R := P.z ^ p + P.t ^ q

theorem map_cusp (f : R →+* S) (p q : ℕ) (P : Point R) :
    f (cusp p q P) = cusp p q (P.map f) := by
  simp only [cusp, Point.map, map_add, map_pow]

/-- One step of the symmetric product to first order in the shear parameter. -/
theorem forward_jet {p q : ℕ} {a b v : R} (ha : 4 * (p : R) * a = 1)
    (hb : 4 * (q : R) * b = 1) (hv : v^2 = 0) (P : Point R) :
    cusp p q (forward a b v P) = (1-v*P.y) * cusp p q P := by
  have h (c : R) : (c*v)^2 = 0 := by rw [mul_pow, hv, mul_zero]
  have scale (c y : R) (n : ℕ) (hc : 4 * (n : R) * c = 1) :
      (1 - 4 * (c*v) * y)^n = 1 - v*y := by
    rw [pow_one_sub (u := 4 * (c*v) * y) (by rw [mul_pow, mul_pow, h]; ring)]
    linear_combination -(v*y) * hc
  simp only [cusp, forward, onT, onZ, pair_jet (h a), pair_jet (h b),
    mul_pow, scale a _ p ha, scale b _ q hb]
  linear_combination -(2 * a * P.y^2 * P.t^q) * hv

end KorasRussell.Cylinders
