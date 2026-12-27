module

public import KorasRussell.Quadrics.Frame

/-!
# An affine chart on the punctured line

The cycle-seven calculation is polynomial in the coordinates and the
inverse of twice the parameter power. Both composites are proved over an
arbitrary commutative ring without cancelling the coordinate x.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Quadric

variable {R : Type*} [CommRing R]

def lower (x y z u : R) := 1+x*y-2*z*u-x*u^2
def jet (x y z u : R) := -2*u-3*x*y*u-z*y+3*z*u^2+x*u^3

theorem forward {x y z u b c : R}
    (unit : 2*b*c=1) (eq : x+x^2*y+z^2= -b) :
    let Z := z+x*u
    let V := lower x y z u
    let H := c*jet x y z u
    Z^2+x*V= -b ∧
    x*H+c*Z*(V-1)=u ∧
    Z-x*u=z ∧
    -2*c*V*(V-1)+2*Z*H-u^2=y := by
  dsimp only [lower, jet]
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination eq
  · linear_combination -2*c*u*eq + u*unit
  · ring
  · linear_combination -2*c*(u^2+y)*eq+(u^2+y)*unit

theorem backward {x Z V H b c : R}
    (unit : 2*b*c=1) (eq : Z^2+x*V= -b)
    {u z y : R}
    (hu : u=x*H+c*Z*(V-1)) (hz : z=Z-x*u)
    (hy : y= -2*c*V*(V-1)+2*Z*H-u^2) :
    x+x^2*y+z^2= -b ∧ z+x*u=Z ∧
    lower x y z u=V ∧ c*jet x y z u=H := by
  have key : x*(y+u^2)=V-1+2*Z*u := by
    linear_combination x*hy-2*Z*hu-2*c*(V-1)*eq+(V-1)*unit
  refine ⟨?_,?_,?_,?_⟩
  · rw [hz]; linear_combination x*key+eq
  · linear_combination hz
  · unfold lower
    rw [hz]; linear_combination key
  · have aux : jet x y z u= -2*u*V-Z*(y+u^2) := by
      unfold jet
      rw [hz]
      linear_combination -2*u*key
    rw [aux]
    linear_combination -2*c*V*hu-c*Z*hy-2*c*H*eq+H*unit

namespace Frame

/-- Shift the diagonal coordinate and retain the independent second scalar. -/
def chart (c : R) (p : Frame R) : Frame R :=
  ⟨p.d+p.x*p.u, p.x, lower p.x p.v p.d p.u, c*jet p.x p.v p.d p.u, p.w⟩

/-- Return to the cubic presentation, using the full transformed scalar. -/
def unchart (c : R) (p : Frame R) : Frame R :=
  let u := p.x*p.u + c*p.d*(p.v-1)
  ⟨p.d - p.x*u, p.x, -2*c*p.v*(p.v-1) + 2*p.d*p.u - u^2, u, p.w⟩

variable {p : Frame R} {b c : R}

theorem chart_quad (hc : 2*b*c = 1) (h : p.Russell b) : (p.chart c).Quad b :=
  (forward (u := p.u) hc h).1

theorem unchart_chart (hc : 2*b*c = 1) (h : p.Russell b) :
    (p.chart c).unchart c = p := by
  obtain ⟨_, hu, hz, hy⟩ := forward (u := p.u) hc h
  ext <;> simp only [chart, unchart, hu, hz, hy]

theorem unchart_russell (hc : 2*b*c = 1) (h : p.Quad b) : (p.unchart c).Russell b :=
  (backward (H := p.u) hc h rfl rfl rfl).1

theorem chart_unchart (hc : 2*b*c = 1) (h : p.Quad b) :
    (p.unchart c).chart c = p := by
  obtain ⟨_, hz, hv, hu⟩ := backward (H := p.u) hc h rfl rfl rfl
  ext <;> simp only [unchart, chart, hz, hv, hu]

/-- The mutually inverse formulas on points with arbitrary ring values. -/
def chartEquiv (hc : 2*b*c = 1) :
    {p : Frame R // p.Russell b} ≃ {p : Frame R // p.Quad b} where
  toFun p := ⟨p.val.chart c, chart_quad hc p.property⟩
  invFun p := ⟨p.val.unchart c, unchart_russell hc p.property⟩
  left_inv p := Subtype.ext (unchart_chart hc p.property)
  right_inv p := Subtype.ext (chart_unchart hc p.property)

@[simp] theorem map_chart {S : Type*} [CommRing S] (f : R →+* S) (p : Frame R) (c : R) :
    (p.chart c).map f = (p.map f).chart (f c) := by
  ext <;> simp [chart, Frame.map, lower, jet, map_ofNat]

@[simp] theorem map_unchart {S : Type*} [CommRing S] (f : R →+* S) (p : Frame R) (c : R) :
    (p.unchart c).map f = (p.map f).unchart (f c) := by
  ext <;> simp [unchart, Frame.map, map_ofNat]

variable {k : Type*} [CommRing k] [Algebra k R] {U : Subalgebra k R}

theorem Inside.chart (hp : p.Inside U) (hc : c ∈ U) : (p.chart c).Inside U := by
  obtain ⟨hd,hx,hv,hu,hw⟩ := hp
  constructor <;> simp only [Frame.chart, lower, jet]
  all_goals
    repeat' first
      | assumption
      | exact U.one_mem
      | exact U.natCast_mem 2
      | exact U.natCast_mem 3
      | apply U.add_mem
      | apply U.mul_mem
      | apply U.neg_mem
      | apply U.sub_mem
      | apply U.pow_mem

theorem Inside.unchart (hp : p.Inside U) (hc : c ∈ U) : (p.unchart c).Inside U := by
  obtain ⟨hd,hx,hv,hu,hw⟩ := hp
  constructor <;> simp only [Frame.unchart]
  all_goals
    repeat' first
      | assumption
      | exact U.one_mem
      | exact U.natCast_mem 2
      | apply U.add_mem
      | apply U.mul_mem
      | apply U.neg_mem
      | apply U.sub_mem
      | apply U.pow_mem

theorem Generates.chart {t s : R} (hp : p.Generates k t s) (hc : 2*b*c = 1)
    (h : p.Russell b) (hmem : ∀ U : Subalgebra k R, t ∈ U → s ∈ U → c ∈ U) :
    (p.chart c).Generates k t s := by
  apply hp.of_recovery
  intro U ht hs hq
  simpa only [unchart_chart hc h] using hq.unchart (hmem U ht hs)

theorem Generates.unchart {t s : R} (hp : p.Generates k t s) (hc : 2*b*c = 1)
    (h : p.Quad b) (hmem : ∀ U : Subalgebra k R, t ∈ U → s ∈ U → c ∈ U) :
    (p.unchart c).Generates k t s := by
  apply hp.of_recovery
  intro U ht hs hq
  simpa only [chart_unchart hc h] using hq.chart (hmem U ht hs)

end Frame
end KorasRussell.Quadric
