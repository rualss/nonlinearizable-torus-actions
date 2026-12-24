module

public import Torus.Double
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Coordinate ring of the double cover

We use the normal form B ⊕ Bt of B[t]/(t² − F). The evaluation and
uniqueness lemmas give the universal property over ℂ, not just over B.
-/

@[expose] public section

noncomputable section
namespace Torus

open MvPolynomial

abbrev B := MvPolynomial (Fin 4) ℂ
def F (e : ℕ) : B := branch e (X 0) (X 1) (X 2) (X 3)
abbrev Cover (f : B) := QuadraticAlgebra B f 0
abbrev Y (e : ℕ) := Cover (F e)

variable {R : Type*} [CommRing R] [Algebra ℂ R] {e : ℕ}

namespace Cover

def base (f : B) := IsScalarTower.toAlgHom ℂ B (Cover f)
def t (f : B) : Cover f := QuadraticAlgebra.omega

@[simp] theorem t_sq (f : B) : t f ^ 2 = base f f := by
  simp [t, sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, base]

theorem decompose {f : B} (v : Cover f) : base f v.re + base f v.im * t f = v := by
  apply QuadraticAlgebra.ext <;> simp [base, t]

/-- Evaluate with arbitrary base map and a chosen square root. -/
def eval {f : B} (g : B →ₐ[ℂ] R) (u : R) (hu : u^2 = g f) : Cover f →ₐ[ℂ] R where
  toFun v := g v.re + g v.im * u
  map_zero' := by simp
  map_one' := by change g 1 + g 0 * u = 1; simp
  map_add' v w := by simp; ring
  map_mul' v w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul, map_zero]
    rw [← hu]
    ring
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply ℂ B (Cover f)]
    simp

@[simp] theorem eval_t {f : B} (g : B →ₐ[ℂ] R) (u : R) (hu : u^2 = g f) :
    eval g u hu (t f) = u := by simp [eval, t]

@[simp] theorem eval_base {f : B} (g : B →ₐ[ℂ] R) (u : R) (hu : u^2 = g f) (w : B) :
    eval g u hu (base f w) = g w := by simp [eval, base]

theorem hom_ext {f : B} {g h : Cover f →ₐ[ℂ] R}
    (hb : ∀ i, g (base f (X i)) = h (base f (X i))) (ht : g (t f) = h (t f)) : g = h := by
  have he : g.comp (base f) = h.comp (base f) := algHom_ext hb
  have hb' (v : B) : g (base f v) = h (base f v) := DFunLike.congr_fun he v
  apply AlgHom.ext
  intro v
  rw [← decompose v, map_add, map_mul, hb', hb', ht, map_add, map_mul]

end Cover

def Four.generic : Four B := ⟨X 0, X 1, X 2, X 3⟩
def Four.eval (q : Four R) : B →ₐ[ℂ] R := aeval ![q.x, q.T, q.Z, q.U]

@[simp] theorem Four.map_eval (q : Four R) : generic.map q.eval = q := by
  ext <;> simp [generic, eval, map]

namespace Double

open Cover

def generic (e : ℕ) : Double e (Y e) where
  x := base (F e) (X 0)
  y := base (F e) (X 1)
  z := base (F e) (X 2)
  u := base (F e) (X 3)
  t := Cover.t (F e)
  eqn := by rw [t_sq]; unfold F branch; simp only [map_add, map_mul, map_pow]; rfl

def eval (d : Double e R) : Y e →ₐ[ℂ] R :=
  Cover.eval (aeval ![d.x,d.y,d.z,d.u]) d.t (by simpa [F, branch] using d.eqn)

@[simp] theorem map_eval (d : Double e R) : (generic e).map d.eval = d := by
  ext <;> simp [generic, map, eval]

theorem map_comp {S : Type*} [CommRing S] [Algebra ℂ S] {A : Type*}
    [CommRing A] [Algebra ℂ A] (d : Double e R) (g : R →ₐ[ℂ] S) (f : S →ₐ[ℂ] A) :
    d.map (f.comp g) = (d.map g).map f := rfl

theorem map_inverse (c : Jet.Chart (e+1)) {S : Type*} [CommRing S] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (q : Four R) :
    ((coordinates c).symm q).map f = (coordinates c).symm (q.map f) := by
  apply (coordinates c).injective
  simp [← map_coordinates]

/-- Proposition 2, with a genuine algebra equivalence to a polynomial ring.
The equivalence is oriented as pullback of Jₑ. -/
def presentation (c : Jet.Chart (e+1)) : B ≃ₐ[ℂ] Y e :=
  let g := (coordinates c (generic e)).eval
  let h := ((coordinates c).symm Four.generic).eval
  AlgEquiv.ofAlgHom g h (by
    have hh : (generic e).map (g.comp h) = generic e := by
      rw [map_comp]
      dsimp only [g, h]
      rw [map_eval, map_inverse, Four.map_eval, Equiv.symm_apply_apply]
    apply Cover.hom_ext
    · intro i
      fin_cases i
      · exact congrArg Double.x hh
      · exact congrArg Double.y hh
      · exact congrArg Double.z hh
      · exact congrArg Double.u hh
    · exact congrArg Double.t hh) (by
    have hg : Four.generic.map (h.comp g) = Four.generic := by
      change (Four.generic.map g).map h = _
      dsimp only [g, h]
      rw [Four.map_eval, map_coordinates, map_eval, Equiv.apply_symm_apply]
    apply algHom_ext
    intro i
    fin_cases i
    · exact congrArg Four.x hg
    · exact congrArg Four.T hg
    · exact congrArg Four.Z hg
    · exact congrArg Four.U hg)

theorem polynomial_ring (e : ℕ) :
    ∃ j : B ≃ₐ[ℂ] Y e, j (X 0) = base (F e) (X 0) := by
  obtain ⟨c⟩ := Jet.chart_exists (e+1)
  refine ⟨presentation c, ?_⟩
  change (coordinates c (generic e)).eval (X 0) = _
  change _ = (generic e).x
  simpa [Four.eval] using (coordinates_graph c (generic e)).x

end Double
end Torus
