module

public import KorasRussell.Quadrics.Transvection

/-!
# Transport by a determinant-one matrix

All formulas act on the three matrix entries only. We first verify an
elementary factorization with an invertible top-left entry. The final
lemma constructs an intertwining matrix for two points of the same quadric.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Quadric.Frame
variable {R : Type*} [CommRing R]

/-- Entries of `G p adj(G)` for a matrix with rows `(a,b)` and `(c,d)`. -/
def act (a b c d : R) (p : Frame R) : Frame R :=
  ⟨(a*p.d+b*p.v)*d - (a*p.x-b*p.d)*c,
    (a*p.x-b*p.d)*a - (a*p.d+b*p.v)*b,
    (c*p.d+d*p.v)*d - (c*p.x-d*p.d)*c,
    p.u, p.w⟩

theorem lower_act (a b c d r : R) (p : Frame R) :
    (act a b c d p).lower r = act a b (r*a+c) (r*b+d) p := by
  ext <;> simp [lower, act] <;> ring

theorem upper_act (a b c d r : R) (p : Frame R) :
    (act a b c d p).upper r = act (a+r*c) (b+r*d) c d p := by
  ext <;> simp [upper, act] <;> ring

theorem diagonal {a i : R} (ha : a*i = 1) (p : Frame R) :
    (((p.lower (-a)).upper (i-1)).lower 1).upper (a-1) = act a 0 0 i p := by
  have he : p.lower (-a) = act 1 0 (-a) 1 p := by
    ext <;> simp [act, lower] <;> ring
  rw [he, upper_act, show 1+(i-1)*(-a) = a by linear_combination -ha,
    zero_add, mul_one, lower_act, one_mul, one_mul, add_neg_cancel, sub_add_cancel,
    upper_act, mul_zero, add_zero, show i-1+(a-1)*i = 0 by linear_combination ha]

theorem decompose {a b c d i : R} (ha : a*i = 1) (hd : a*d-b*c = 1) (p : Frame R) :
    (((((p.upper (b*i)).lower (-a)).upper (i-1)).lower 1).upper (a-1)).lower (c*i) =
      act a b c d p := by
  have he : act a 0 0 i (p.upper (b*i)) = act a b 0 i p := by
    have hu : p.upper (b*i) = act 1 (b*i) 0 1 p := by
      ext <;> simp [act, upper]
      ring
    rw [hu]
    have hm (r : R) : act a 0 0 i (act 1 r 0 1 p) = act a (a*r) 0 i p := by
      ext <;> simp [act] <;> ring
    rw [hm, mul_left_comm a b, ha, mul_one]
  rw [diagonal ha, he, lower_act, mul_assoc c i, mul_comm i a, ha, mul_one, add_zero]
  have h : c*i*b + i = d := by linear_combination d*ha - i*hd
  rw [h]

theorem intertwining {p q : Frame R} {a b c d : R}
    (hd : a*d-b*c = 1)
    (h₁ : a*p.d+b*p.v = q.d*a+q.x*c)
    (h₂ : a*p.x-b*p.d = q.d*b+q.x*d)
    (h₃ : c*p.d+d*p.v = q.v*a-q.d*c)
    (h₄ : c*p.x-d*p.d = q.v*b-q.d*d) :
    act a b c d p = {q with u := p.u, w := p.w} := by
  ext <;> simp only [act, h₁, h₂, h₃, h₄]
  · linear_combination q.d*hd
  · linear_combination q.x*hd
  · linear_combination q.v*hd

/-- For `F` with rows `(0,1)`, `(-Y,0)`, the matrix `qF + Fp`
intertwines `p` and `q`. A scalar factor normalizes its determinant. -/
theorem move_between {p q : Frame R} {δ : R} (hp : p.Quad δ) (hq : q.Quad δ)
    (Y r : R)
    (hd : (r*(p.v-q.x*Y))*(r*(q.v-p.x*Y)) - (r*(q.d-p.d))*(r*(Y*(q.d-p.d))) = 1) :
    act (r*(p.v-q.x*Y)) (r*(q.d-p.d)) (r*(Y*(q.d-p.d))) (r*(q.v-p.x*Y)) p =
      {q with u := p.u, w := p.w} := by
  unfold Quad at hp hq
  apply intertwining hd
  · ring
  · linear_combination r*hp - r*hq
  · linear_combination -r*Y*hp + r*Y*hq
  · ring

end KorasRussell.Quadric.Frame
