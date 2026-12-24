module

public import Torus.Shear

/-!
# The double covers

An isomorphism on points over *all* commutative complex algebras, natural
in the algebra. The graph formulation avoids division by x and by y.
-/

@[expose] public section

noncomputable section
namespace Torus

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The branch polynomial in the coordinates of the base. -/
def branch (e : ℕ) (x y z u : R) : R :=
  y + x * (x^e*z + y^2*(y*u+z^2))

theorem branch_eq (e : ℕ) (x y z u : R) :
    branch e x y z u = y * (1+x*y*(y*u+z^2)) + x^(e+1)*z := by
  unfold branch
  ring

@[ext] structure Double (e : ℕ) (R : Type*) [CommRing R] where
  x : R
  y : R
  z : R
  u : R
  t : R
  eqn : t^2 = branch e x y z u

@[ext] structure Four (R : Type*) where
  x : R
  T : R
  Z : R
  U : R

variable {e : ℕ} [Algebra ℂ R] [Algebra ℂ S]

def Double.map (f : R →ₐ[ℂ] S) (d : Double e R) : Double e S where
  x := f d.x
  y := f d.y
  z := f d.z
  u := f d.u
  t := f d.t
  eqn := by simpa [branch] using congrArg f d.eqn

def Four.map (f : R →ₐ[ℂ] S) (q : Four R) : Four S :=
  ⟨f q.x, f q.T, f q.Z, f q.U⟩

namespace Jet

theorem ev_comp (φ : P ≃ₐ[ℂ] P) (hφ : φ r = r) (s t p : R) (w : P) :
    ev s (ev s t p (φ a)) (ev s t p (φ b)) w = ev s t p (φ w) := by
  have h : ev s (ev s t p (φ a)) (ev s t p (φ b)) = (ev s t p).comp φ.toAlgHom :=
    Jet.ext (by simp [hφ]) (by simp) (by simp)
  exact DFunLike.congr_fun h w

theorem invert (φ : P ≃ₐ[ℂ] P) (hφ : φ r = r) (s t p : R) (w : P) :
    ev s (ev s t p (φ a)) (ev s t p (φ b)) (φ.symm w) = ev s t p w := by
  rw [ev_comp φ hφ, AlgEquiv.apply_symm_apply]

end Jet

namespace Double

open Jet
variable (c : Chart (e+1))

def p (d : Double e R) := d.y*d.u+d.z^2
def value (d : Double e R) : Jet.P →ₐ[ℂ] R := ev (d.x*d.y) d.t d.p
def L (d : Double e R) (Z : R) := d.y^(e+1) * d.value c.H - d.p*Z
def correction (d : Double e R) (Z : R) :=
  d.x * (d.value c.Q₁ - (Z + d.z) * d.L c Z)

structure Graph (d : Double e R) (q : Four R) : Prop where
  x : q.x = d.x
  T : q.T = d.value (c.φ a)
  y : q.T^2 = d.y + d.x^(e+1) * q.Z
  z : q.Z = d.z + d.x*d.y * d.L c q.Z
  u : q.U = d.u + d.correction c q.Z

omit [Algebra ℂ R] in
private theorem coprime (x y p : R) (k : ℕ) :
    IsCoprime (1+x*y*p) (x^k) :=
  IsCoprime.pow_right (show IsCoprime (1+x*y*p) x from ⟨1, -y*p, by ring⟩)

omit [Algebra ℂ R] in
private theorem glue {s t m n : R} (h : IsCoprime s t) (he : s*m = t*n) :
    ∃! z, t*z = m ∧ s*z = n := by
  obtain ⟨i, j, hij⟩ := h
  refine ⟨i*n+j*m, ⟨?_, ?_⟩, ?_⟩
  · linear_combination m * hij - i * he
  · linear_combination n * hij + j * he
  · rintro z ⟨ht, hs⟩
    linear_combination i * hs + j * ht - z * hij

private theorem error (d : Double e R) :
    (1 + d.x*d.y*d.p) * (d.value (c.φ a))^2 =
      d.t^2 + (d.x*d.y)^(e+1+1) * d.value c.H := by
  simpa only [map_mul, map_one, map_add, map_pow, value, ev_a, ev_r, ev_b]
    using congrArg d.value c.first

private theorem Z_unique (d : Double e R) :
    ∃! Z, (d.value (c.φ a))^2 = d.y + d.x^(e+1)*Z ∧
      Z = d.z + d.x*d.y * d.L c Z := by
  have hd : d.t^2 = d.y * (1+d.x*d.y*d.p) + d.x^(e+1)*d.z :=
    d.eqn.trans (branch_eq _ _ _ _ _)
  have he : (1+d.x*d.y*d.p)*((d.value (c.φ a))^2-d.y) =
      d.x^(e+1)*(d.z+d.x*d.y*d.y^(e+1)*d.value c.H) := by
    linear_combination error c d + hd
  refine (existsUnique_congr ?_).mp (glue (coprime _ _ _ _) he)
  intro Z
  unfold L
  constructor
  · rintro ⟨h, g⟩
    constructor
    · linear_combination -h
    · linear_combination g
  · rintro ⟨h, g⟩
    constructor
    · linear_combination -h
    · linear_combination g

theorem graph_total (d : Double e R) : ∃! q, Graph c d q := by
  obtain ⟨Z, ⟨hy,hz⟩, hu⟩ := Z_unique c d
  refine ⟨⟨d.x, d.value (c.φ a), Z, d.u + d.correction c Z⟩,
    ⟨rfl, rfl, hy, hz, rfl⟩, ?_⟩
  intro q h
  have hZ := hu q.Z ⟨by rw [← h.T]; exact h.y, h.z⟩
  exact Four.ext h.x h.T hZ (h.u.trans (by rw [hZ]))

theorem Graph.P_eq {d : Double e R} {q : Four R} (h : Graph c d q) :
    d.y*q.U + q.Z^2 = d.value (c.φ b) := by
  have hQ : d.value (c.φ b) = d.p + d.x*d.y*d.value c.Q₁ := by
    simpa only [value, map_add, map_mul, ev_r, ev_b] using congrArg d.value c.second
  rw [hQ, h.u, correction]
  change _ = (d.y*d.u+d.z^2) + _
  linear_combination (q.Z+d.z) * h.z

theorem graph_surjective (q : Four R) : ∃ d, Graph c d q := by
  let y := q.T^2 - q.x^(e+1)*q.Z
  let P' := y*q.U + q.Z^2
  let old := (ev (q.x*y) q.T P').comp c.φ.symm.toAlgHom
  have hr : old r = q.x*y := by
    have hr' : c.φ.symm r = r := c.φ.symm_apply_eq.mpr c.based.fixed.symm
    simp [old, hr']
  have ht : old (c.φ a) = q.T := by simp [old]
  have hb : old (c.φ b) = P' := by simp [old]
  let l := y^(e+1)*old c.H - old b*q.Z
  let z := q.Z - q.x*y*l
  let u := q.U - q.x*(old c.Q₁ - (q.Z+z)*l)
  have hz : q.Z = z + q.x*y*l := by simp [z]
  have hu : q.U = u + q.x*(old c.Q₁ - (q.Z+z)*l) := by simp [u]
  have hy : q.T^2 = y + q.x^(e+1)*q.Z := by simp [y]
  have hp : y*u+z^2 = old b := by
    have hQ : y*q.U + q.Z^2 = old b + q.x*y*old c.Q₁ := by
      simpa only [map_add, map_mul, hr, hb, P'] using congrArg old c.second
    linear_combination hQ - y * hu - (q.Z+z) * hz
  have ht2 : old a ^ 2 = branch e q.x y z u := by
    have hH := congrArg old c.first
    simp only [map_add, map_mul, map_one, map_pow, ht, hr] at hH
    rw [branch_eq, hp]
    dsimp only [l] at hz
    rw [mul_pow] at hH
    linear_combination -hH + (1+q.x*y*old b) * hy + q.x^(e+1) * hz
  let d : Double e R := ⟨q.x, y, z, u, old a, ht2⟩
  have hval : d.value = old := by
    change ev (q.x*y) (old a) (y*u+z^2) = old
    exact Jet.ext (by rw [ev_r, hr]) (by rw [ev_a]) (by rw [ev_b, hp])
  have hl : d.L c q.Z = l := by
    unfold L
    rw [hval]
    change y^(e+1) * old c.H - (y*u+z^2)*q.Z = l
    rw [hp]
  exact ⟨d, rfl, by rw [hval, ht], hy, by rw [hl]; exact hz,
    by rw [correction, hval, hl]; exact hu⟩

theorem graph_injective {d d' : Double e R} {q : Four R}
    (h : Graph c d q) (h' : Graph c d' q) : d = d' := by
  have hx := h.x.symm.trans h'.x
  have hy : d.y = d'.y := by
    have h₁ := h.y
    rw [hx] at h₁
    exact add_right_cancel (h₁.symm.trans h'.y)
  have hv : d.value = d'.value := by
    have he : d.value.comp c.φ.toAlgHom = d'.value.comp c.φ.toAlgHom := by
      refine Jet.ext ?_ (h.T.symm.trans h'.T) ?_
      · simp [c.based.fixed, value, hx, hy]
      · change d.value (c.φ b) = d'.value (c.φ b)
        rw [← h.P_eq, ← h'.P_eq, hy]
    exact AlgHom.ext fun w => by simpa using DFunLike.congr_fun he (c.φ.symm w)
  have hp : d.p = d'.p := by simpa [value] using DFunLike.congr_fun hv b
  have ht : d.t = d'.t := by simpa [value] using DFunLike.congr_fun hv a
  have hl : d.L c q.Z = d'.L c q.Z := by rw [L, L, hv, hp, hy]
  have hz : d.z = d'.z := by
    have h₁ := h.z
    rw [hx, hy, hl] at h₁
    exact add_right_cancel (h₁.symm.trans h'.z)
  have h₁ := h.u
  rw [correction, hx, hv, hz, hl] at h₁
  exact Double.ext hx hy hz (add_right_cancel (h₁.symm.trans h'.u)) ht

/-- The isomorphism Jₑ. Its graph is polynomial and single-valued in both directions. -/
def coordinates : Double e R ≃ Four R where
  toFun d := (graph_total c d).exists.choose
  invFun q := (graph_surjective c q).choose
  left_inv d := graph_injective c (Exists.choose_spec (graph_surjective c _))
    (graph_total c d).exists.choose_spec
  right_inv q := (graph_total c _).unique (Exists.choose_spec _)
    (graph_surjective c q).choose_spec

theorem coordinates_graph (d : Double e R) : Graph c d (coordinates c d) :=
  (graph_total c d).exists.choose_spec

theorem map_coordinates (f : R →ₐ[ℂ] S) (d : Double e R) :
    (coordinates c d).map f = coordinates c (d.map f) := by
  apply (graph_total c _).unique _ (coordinates_graph c _)
  have h := coordinates_graph c d
  constructor
  · exact congrArg f h.x
  · simpa only [Four.map, map, value, p, map_ev, map_mul, map_pow, map_add]
      using congrArg f h.T
  · simpa only [Four.map, map, map_pow, map_add, map_mul] using congrArg f h.y
  · simpa only [Four.map, map, L, value, p, map_ev, map_mul, map_pow, map_add, map_sub]
      using congrArg f h.z
  · simpa only [Four.map, map, correction, L, value, p, map_ev, map_mul, map_pow, map_add, map_sub]
      using congrArg f h.u

theorem coordinates_at_zero (d : Double e R) (hx : d.x = 0) :
    coordinates c d = ⟨0, d.t, d.z, d.u⟩ := by
  have h := coordinates_graph c d
  apply Four.ext (h.x.trans hx) _ _ _
  · obtain ⟨w, hw⟩ := c.based.first
    have ht := congrArg d.value hw
    simp only [map_sub, map_mul, value, ev_a, ev_r, hx, zero_mul, sub_eq_zero] at ht
    apply h.T.trans; simpa [value, hx] using ht
  · simpa [hx] using h.z
  · simpa [correction, hx] using h.u

end Double
end Torus
