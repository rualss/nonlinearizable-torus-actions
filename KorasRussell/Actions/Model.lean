module

public import KorasRussell.Actions.Basic
public import KorasRussell.Stabilization.Family

/-!
# The weighted hypersurface and the affine-space chart

The chart is induced by a polynomial-algebra equivalence and is natural
over all commutative complex algebras. The weights on x, y, z, t are
2q, −2q(d−1), q, 2. Each additional variable has its own scaling.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus MvPolynomial

@[ext] structure Point (q d : ℕ) (R : Type) [CommRing R] where
  x : R
  y : R
  z : R
  t : R
  eqn : x+x^d*y+z^2+t^q = 0

abbrev Model (q d m : ℕ) (R : Type) [CommRing R] := Point q d R × (Fin m → R)

abbrev Chart (q d n m : ℕ) :=
  MvPolynomial (Fin m) (KR ℂ 2 q d) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ

variable {q d n m : ℕ} {R S : Type} [CommRing R] [CommRing S]

def Point.map (f : R →+* S) (p : Point q d R) : Point q d S :=
  ⟨f p.x, f p.y, f p.z, f p.t, by
    simpa only [map_add,map_mul,map_pow,map_zero] using congrArg f p.eqn⟩

def wy (q d : ℕ) : ℤ := -(2*(q:ℤ)*(d-1))

theorem semiInvariant (q d : ℕ) (a : Rˣ) (x y z t : R) :
    χ a (2*q)*x + (χ a (2*q)*x)^d * (χ a (wy q d)*y) +
        (χ a q*z)^2 + (χ a 2*t)^q =
      χ a (2*q) * (x+x^d*y+z^2+t^q) := by
  have he : 2*(q:ℤ)*d+wy q d = 2*q := by unfold wy; ring
  rw [mul_pow,mul_pow,mul_pow,χ.power,χ.power,χ.power,
    mul_mul_mul_comm (χ a _) (x^d),χ.prod,he]
  simp only [Nat.cast_ofNat, mul_comm (q:ℤ) 2]
  ring

def Point.scale (a : Rˣ) (p : Point q d R) : Point q d R :=
  ⟨χ a (2*q)*p.x, χ a (wy q d)*p.y, χ a q*p.z, χ a 2*p.t,
    by rw [semiInvariant,p.eqn,mul_zero]⟩

def act (g : GroupT m R) (p : Model q d m R) : Model q d m R :=
  (p.1.scale g.1,fun i => (g.2 i : R)*p.2 i)

theorem act_one (p : Model q d m R) : act 1 p = p := by
  apply Prod.ext
  · apply Point.ext <;> simp [act,Point.scale]
  · funext i; simp [act]

theorem act_mul (g h : GroupT m R) (p : Model q d m R) :
    act (g*h) p = act g (act h p) := by
  apply Prod.ext
  · apply Point.ext <;> simp [act,Point.scale,χ.mul,mul_assoc]
  · funext i; simp [act,mul_assoc]

variable [Algebra ℂ R] [Algebra ℂ S]

def mapModel (f : R →ₐ[ℂ] S) (p : Model q d m R) : Model q d m S :=
  (p.1.map f.toRingHom, f ∘ p.2)

theorem map_act (f : R →ₐ[ℂ] S) (g : GroupT m R) (p : Model q d m R) :
    mapModel f (act g p) = act (groupMap f g) (mapModel f p) := by
  apply Prod.ext
  · apply Point.ext <;> simp [act,Point.scale,Point.map,mapModel,groupMap,χ.map]
  · funext i
    exact map_mul f _ _

def modelHom (p : Model q d m R) :
    MvPolynomial (Fin m) (KR ℂ 2 q d) →ₐ[ℂ] R :=
  PolynomialCover.extend (KR.lift ℂ 2 q d p.1.x p.1.y p.1.z p.1.t p.1.eqn) p.2

def ofHom (g : MvPolynomial (Fin m) (KR ℂ 2 q d) →ₐ[ℂ] R) : Model q d m R :=
  (⟨g (C (KR.x ℂ 2 q d)),g (C (KR.y ℂ 2 q d)),g (C (KR.z ℂ 2 q d)),
    g (C (KR.t ℂ 2 q d)), by
      have h := congrArg (g.toRingHom.comp C) (KR.rel ℂ 2 q d)
      simp only [map_add, map_mul, map_pow, map_zero] at h
      exact h⟩,fun i => g (X i))

theorem hom_ofHom (g : MvPolynomial (Fin m) (KR ℂ 2 q d) →ₐ[ℂ] R) :
    modelHom (ofHom g) = g := by
  apply MvPolynomial.algHom_ext'
  · apply KR.hom_ext <;>
      simp [modelHom,ofHom,algebraMap_eq]
  · intro i
    simp [modelHom,ofHom]

theorem ofHom_hom (p : Model q d m R) : ofHom (modelHom p) = p := by
  apply Prod.ext
  · apply Point.ext <;> simp [modelHom,ofHom]
  · funext i; simp [modelHom,ofHom]

def chart (e : Chart q d n m) : Space n R ≃ Model q d m R where
  toFun p := ofHom ((aeval p).comp e.toAlgHom)
  invFun p := fun i => modelHom p (e.symm (X i))
  left_inv p := by
    funext i
    dsimp only
    rw [hom_ofHom,AlgHom.comp_apply]
    change aeval p (e (e.symm (X i))) = _
    rw [AlgEquiv.apply_symm_apply,aeval_X]
  right_inv p := by
    have h : aeval (R := ℂ) (fun i => modelHom p (e.symm (X i))) =
        (modelHom p).comp e.symm.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      rfl
    dsimp only
    rw [h, AlgHom.comp_assoc, AlgEquiv.symm_comp, AlgHom.comp_id, ofHom_hom]

theorem map_chart (e : Chart q d n m) (f : R →ₐ[ℂ] S) (p : Space n R) :
    mapModel f (chart e p) = chart e (f ∘ p) := by
  have he : f.comp (aeval (R := ℂ) p) = aeval (f ∘ p) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    rfl
  change ofHom ((f.comp (aeval p)).comp e.toAlgHom) = _
  rw [he]
  rfl

theorem map_unchart (e : Chart q d n m) (f : R →ₐ[ℂ] S) (p : Model q d m R) :
    f ∘ (chart e).symm p = (chart e).symm (mapModel f p) := by
  apply (chart e).injective
  rw [← map_chart, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Pull the model action back to affine space. -/
def action (e : Chart q d n m) : Action n m where
  act g p := (chart e).symm (act g (chart e p))
  identity p := by rw [act_one,Equiv.symm_apply_apply]
  mult g h p := by rw [act_mul,Equiv.apply_symm_apply]
  natural f g p := by rw [map_unchart,map_act,map_chart]

theorem chart_act (e : Chart q d n m) (g : GroupT m R) (p : Space n R) :
    chart e ((action e).act g p) = act g (chart e p) := (chart e).apply_symm_apply _

theorem act_unchart (e : Chart q d n m) (g : GroupT m R) (p : Model q d m R) :
    (action e).act g ((chart e).symm p) = (chart e).symm (act g p) := by
  change (chart e).symm (act g (chart e ((chart e).symm p))) = _
  rw [Equiv.apply_symm_apply]

theorem chart_exists (q d n m : ℕ) (hq : Odd q) (hd : 2 ≤ d) (hm : 2 ≤ m)
    (hn : m+3=n) : Nonempty (Chart q d n m) := by
  subst n
  exact oddPolynomialHigher ℂ q d m hq hd hm

end KorasRussell.Actions
