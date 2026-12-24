module

public import Torus.Double
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Regular split torus actions

We use the functor of points of affine space. A chart (or action) is
required to commute with every morphism of complex algebras. Thus every
coordinate is obtained by substitution in its value on the universal
point. For the torus the universal coordinates are units.
-/

@[expose] public section

noncomputable section
namespace Torus

abbrev Aff (d : ℕ) (R : Type) := (Fin 4 → R) × (Fin d → R)
abbrev GroupT (d : ℕ) (R : Type) [CommRing R] := Rˣ × (Fin d → Rˣ)
abbrev Model (e d : ℕ) (R : Type) [CommRing R] := Double e R × (Fin d → R)

variable {e d : ℕ} {R S : Type} [CommRing R] [CommRing S]

def affMap (f : R → S) (v : Aff d R) : Aff d S := (f ∘ v.1,f ∘ v.2)

variable [Algebra ℂ R] [Algebra ℂ S]

def groupMap (f : R →ₐ[ℂ] S) (g : GroupT d R) : GroupT d S :=
  (Units.map f.toRingHom.toMonoidHom g.1, fun i => Units.map f.toRingHom.toMonoidHom (g.2 i))

def modelMap (f : R →ₐ[ℂ] S) (q : Model e d R) : Model e d S :=
  (q.1.map f, f ∘ q.2)

/-- A polynomial change of coordinates, including a polynomial inverse. -/
structure Change (d : ℕ) where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Aff d R ≃ Aff d R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (v : Aff d R), affMap f (app v) = app (affMap f v)

structure Action (d : ℕ) where
  act : ∀ {R : Type} [CommRing R] [Algebra ℂ R], GroupT d R → Aff d R → Aff d R
  identity : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (q : Aff d R), act 1 q = q
  mult : ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g h : GroupT d R) (q : Aff d R),
    act (g*h) q = act g (act h q)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (g : GroupT d R) (q : Aff d R),
    affMap f (act g q) = act (groupMap f g) (affMap f q)

namespace Action
variable (A : Action d)

def Linearizable : Prop :=
  ∃ J : Change d, ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : GroupT d R),
    ∃ L : Aff d R →ₗ[R] Aff d R, ∀ q, J.app (A.act g q) = L (J.app q)

def Fixed (q : Aff d ℂ) : Prop := ∀ g, A.act g q = q

def Effective : Prop := ∀ {R : Type} [CommRing R] [Algebra ℂ R] (g : GroupT d R),
  (∀ q, A.act g q = q) → g = 1

/-- A nonempty principal open set where the orbit maps are injective
over all algebras (scheme-theoretically trivial stabilizers). -/
def GenericallyFree : Prop :=
  ∃ f : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Aff d R → R,
    (∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
      (φ : R →ₐ[ℂ] S) (q : Aff d R), φ (f q) = f (affMap φ q)) ∧
    (∃ q : Aff d ℂ, f q ≠ 0) ∧
    ∀ {R : Type} [CommRing R] [Algebra ℂ R] (q : Aff d R), IsUnit (f q) →
      Function.Injective (fun g => A.act g q)

/-- We even permit arbitrary abstract automorphisms of the complex torus. -/
def Conjugate (A' : Action d) : Prop :=
  ∃ (J : Change d) (α : GroupT d ℂ ≃* GroupT d ℂ),
    ∀ g q, J.app (A.act g q) = A'.act (α g) (J.app q)

end Action

/-- The character of weight n, evaluated before forgetting the unit structure. -/
def χ (a : Rˣ) (n : ℤ) : R := ↑(a^n)

namespace χ
variable (a b : Rˣ) (m n : ℤ)
omit [Algebra ℂ R] in
theorem prod : χ a m * χ a n = χ a (m+n) := by simp [χ,zpow_add]
omit [Algebra ℂ R] in
theorem power (i : ℕ) : χ a m ^ i = χ a (m*i) := by simp [χ,zpow_mul]
omit [Algebra ℂ R] in
@[simp] theorem one : χ (1:Rˣ) n = 1 := by simp [χ]
omit [Algebra ℂ R] in
theorem mul : χ (a*b) n = χ a n * χ b n := by simp [χ,mul_zpow]
theorem map (f : R →ₐ[ℂ] S) : f (χ a n) = χ (Units.map f.toRingHom.toMonoidHom a) n := by
  unfold χ
  rw [← map_zpow]
  rfl
omit [Algebra ℂ R] in
theorem even (m : ℤ) : χ (-1:Rˣ) (2*m) = 1 := by
  simp [χ, zpow_mul]
omit [Algebra ℂ R] in
theorem odd (m : ℤ) : χ (-1:Rˣ) (2*m+1) = -1 := by
  rw [← prod, even]
  simp [χ]
end χ

namespace Double

omit [Algebra ℂ R] in
theorem semi_invariant (e : ℕ) (a : Rˣ) (x y z u : R) :
    branch e (χ a 6*x) (χ a (4*e+2)*y) (χ a (-2*(e+2))*z) (χ a (-2*(4*e+5))*u) =
      χ a (4*e+2) * branch e x y z u := by
  have hp : χ a (4*e+2)*y * (χ a (-2*(4*e+5))*u) + (χ a (-2*(e+2))*z)^2 =
      χ a (-4*(e+2))*(y*u+z^2) := by
    rw [mul_mul_mul_comm, mul_pow, χ.prod, χ.power,
      show (4*(e:ℤ)+2)+ -2*(4*e+5) = -4*(e+2) by ring,
      show -2*((e:ℤ)+2)*(↑(2:ℕ)) = -4*(e+2) by ring, ← mul_add]
  have hv : (χ a 6*x)^e * (χ a (-2*(e+2))*z) +
      (χ a (4*e+2)*y)^2 * (χ a (-4*(e+2))*(y*u+z^2)) =
      χ a (4*e-4)*(x^e*z+y^2*(y*u+z^2)) := by
    rw [mul_pow, mul_pow, mul_mul_mul_comm, χ.power, χ.prod,
      mul_mul_mul_comm (χ a (4*e+2)^2), χ.power, χ.prod,
      show 6*(e:ℤ)+ -2*(e+2) = 4*e-4 by ring,
      show (4*(e:ℤ)+2)*(↑(2:ℕ)) + -4*(e+2) = 4*e-4 by ring, ← mul_add]
  unfold branch
  rw [hp,hv,mul_mul_mul_comm,χ.prod,show 6+(4*(e:ℤ)-4) = 4*e+2 by ring,← mul_add]

def scale (a : Rˣ) (q : Double e R) : Double e R where
  x := χ a 6*q.x
  y := χ a (4*e+2)*q.y
  z := χ a (-2*(e+2))*q.z
  u := χ a (-2*(4*e+5))*q.u
  t := χ a (2*e+1)*q.t
  eqn := by
    rw [semi_invariant, mul_pow, q.eqn, χ.power,
      show (2*(e:ℤ)+1)*↑(2:ℕ) = 4*e+2 by ring]

def origin (e : ℕ) (R : Type) [CommRing R] : Double e R :=
  ⟨0,0,0,0,0,by simp [branch]⟩

def deck (q : Double e R) : Double e R :=
  ⟨q.x,q.y,q.z,q.u,-q.t,by rw [neg_sq,q.eqn]⟩

omit [Algebra ℂ R] in
theorem minus_one (q : Double e R) : scale (-1) q = q.deck := by
  have h₁ : χ (-1:Rˣ) 6 = 1 := χ.even 3
  have h₂ := χ.even (R := R) (2*e+1)
  have h₃ := χ.even (R := R) (-((e:ℤ)+2))
  have h₄ := χ.even (R := R) (-(4*(e:ℤ)+5))
  rw [show 2*(2*(e:ℤ)+1) = 4*e+2 by ring] at h₂
  rw [← neg_mul_eq_mul_neg] at h₃ h₄
  ext <;> simp [scale,deck,h₁,h₂,h₃,h₄,χ.odd]

omit [Algebra ℂ R] in
@[simp] theorem scale_one (q : Double e R) : scale 1 q = q := by ext <;> simp [scale]

omit [Algebra ℂ R] in
theorem scale_mul (a b : Rˣ) (q : Double e R) : scale (a*b) q = scale a (scale b q) := by
  ext <;> simp [scale, χ.mul, mul_assoc]

theorem scale_map (f : R →ₐ[ℂ] S) (a : Rˣ) (q : Double e R) :
    (scale a q).map f = scale (Units.map f.toRingHom.toMonoidHom a) (q.map f) := by
  ext <;> simp [scale, map, χ.map]

def act (g : GroupT d R) (q : Model e d R) : Model e d R :=
  (scale g.1 q.1, fun i => (g.2 i : R)*q.2 i)

def toVec : Four R ≃ (Fin 4 → R) where
  toFun q := ![q.x,q.T,q.Z,q.U]
  invFun v := ⟨v 0,v 1,v 2,v 3⟩
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

variable (c : Jet.Chart (e+1))
def chart : Model e d R ≃ Aff d R :=
  ((coordinates c).trans toVec).prodCongr (Equiv.refl _)

theorem chart_map (f : R →ₐ[ℂ] S) (q : Model e d R) :
    affMap f (chart c q) = chart c (modelMap f q) := by
  apply Prod.ext
  · change (f ∘ toVec (coordinates c q.1)) = toVec (coordinates c (q.1.map f))
    rw [← map_coordinates]
    funext i
    fin_cases i <;> rfl
  · rfl

theorem unchart_map (f : R →ₐ[ℂ] S) (q : Aff d R) :
    modelMap f ((chart c).symm q) = (chart c).symm (affMap f q) := by
  apply (chart c).injective
  simp only [← chart_map, Equiv.apply_symm_apply]

def action (d : ℕ) : Action d where
  act g q := chart c (act g ((chart c).symm q))
  identity q := by
    rw [← Equiv.eq_symm_apply]
    apply Prod.ext
    · exact scale_one _
    · funext i; simp [act]
  mult g h q := by
    rw [Equiv.symm_apply_apply]
    apply congrArg (chart c)
    apply Prod.ext
    · exact scale_mul _ _ _
    · funext i; simp [act,mul_assoc]
  natural f g q := by
    rw [chart_map, ← unchart_map]
    apply congrArg (chart c)
    apply Prod.ext
    · exact scale_map _ _ _
    · funext i; exact map_mul f _ _

theorem act_chart (g : GroupT d R) (q : Model e d R) :
    (action c d).act g (chart c q) = chart c (act g q) := by
  simp [action]
end Double
end Torus
