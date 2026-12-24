module

public import Torus.Cubic.Point
public import Torus.Orbits

/-! # The torus on the stabilized cubic -/

@[expose] public section
noncomputable section
namespace Torus.Cubic

abbrev Space (d : ℕ) (R : Type) [CommRing R] := Point R × (Fin d → R)

variable {d : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem semi_invariant (a : Rˣ) (x y z u : R) :
    branch (χ a 21*x) (χ a 150*y) (χ a (-33)*z) (χ a (-249)*u) =
      χ a 150 * branch x y z u := by
  have hp : pp (χ a 150*y) (χ a (-33)*z) (χ a (-249)*u) = χ a (-99)*pp y z u := by
    unfold pp
    rw [mul_pow,mul_mul_mul_comm,χ.prod,χ.power,mul_add]
    rfl
  have hv : vv (χ a 21*x) (χ a 150*y) (χ a (-33)*z) (χ a (-249)*u) =
      χ a 51*vv x y z u := by
    unfold vv
    rw [hp,mul_pow,mul_mul_mul_comm,χ.power,χ.prod,
      mul_mul_mul_comm (χ a 150),χ.prod,mul_add (χ a 51)]
    rfl
  have hw : ww (χ a 21*x) (χ a 150*y) (χ a (-33)*z) (χ a (-249)*u) =
      χ a 3*ww x y z u := by
    unfold ww
    rw [hp,hv,mul_pow,mul_mul_mul_comm,χ.power,χ.prod,
      mul_pow (χ a 51),χ.power,mul_pow (χ a 21),mul_mul_mul_comm (χ a 21^4),
      χ.power,χ.prod,mul_mul_mul_comm (χ a _),χ.prod,mul_pow (χ a 21),
      mul_pow (χ a (-33)),mul_mul_mul_comm (χ a 21^8),χ.power,χ.power,χ.prod]
    change χ a 3 * (x^12*u) - χ a (-99)*pp y z u *
      (χ a 102*(vv x y z u^2)+χ a 102*(x^4*z*vv x y z u)+χ a 102*(x^8*z^2)) = _
    rw [← mul_add,← mul_add,mul_mul_mul_comm (χ a (-99)),χ.prod,mul_sub]
    rfl
  unfold branch
  rw [hv,hw,mul_mul_mul_comm (χ a 21),χ.prod,mul_mul_mul_comm,χ.prod,mul_pow,χ.power,mul_add]
  rfl

def scale (a : Rˣ) (p : Point R) : Point R where
  x := χ a 21*p.x
  y := χ a 150*p.y
  z := χ a (-33)*p.z
  u := χ a (-249)*p.u
  t := χ a 50*p.t
  eqn := by rw [semi_invariant,mul_pow,χ.power,p.eqn]; rfl

@[simp] theorem scale_one (q : Point R) : scale 1 q = q := by ext <;> simp [scale]

theorem scale_mul (a b : Rˣ) (q : Point R) : scale (a*b) q = scale a (scale b q) := by
  ext <;> simp [scale, χ.mul, mul_assoc]

def act (g : GroupT d R) (q : Space d R) : Space d R :=
  (scale g.1 q.1, fun i => (g.2 i : R)*q.2 i)

def zeroPoint (d : ℕ) (R : Type) [CommRing R] : Space d R := (origin R, 0)

variable [Algebra ℂ R] [Algebra ℂ S]

theorem scale_map (f : R →ₐ[ℂ] S) (a : Rˣ) (q : Point R) :
    (scale a q).map f = scale (Units.map f.toRingHom.toMonoidHom a) (q.map f) := by
  ext <;> simp [scale, Point.map, χ.map]

def spaceMap (f : R →ₐ[ℂ] S) (q : Space d R) : Space d S :=
  (q.1.map f, f ∘ q.2)

structure Chart (d : ℕ) where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Space d R ≃ Aff d R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (q : Space d R), affMap f (app q) = app (spaceMap f q)

def Chart.extend (J : IsoFive) (d : ℕ) : Chart (d+1) where
  app {R} _ _ :=
    ((Equiv.refl (Point R)).prodCongr (Fin.consEquiv (fun _ => R)).symm).trans
    ((Equiv.prodAssoc _ _ _).symm.trans
    ((J.app.prodCongr (Equiv.refl _)).trans
    ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr (Fin.consEquiv (fun _ => R))))))
  natural {R S} _ _ _ _ f q := by
    have H := J.natural f (q.1,q.2 0)
    apply Prod.ext
    · have h := congrArg Prod.fst H; exact h
    · funext i
      cases i using Fin.cases with
      | zero => exact congrArg Prod.snd H
      | succ i =>
        change f (Fin.cons (α := fun _ => R) (J.app (q.1,q.2 0)).2 (Fin.tail q.2) i.succ) =
          Fin.cons (α := fun _ => S) (J.app (q.1.map f,f (q.2 0))).2 (Fin.tail (f ∘ q.2)) i.succ
        rw [Fin.cons_succ,Fin.cons_succ]
        rfl

theorem chart_exists (hd : 0 < d) : Nonempty (Chart d) := by
  obtain ⟨J⟩ := cylinder
  cases d with
  | zero => omega
  | succ d => exact ⟨Chart.extend J d⟩

variable (c : Chart d)

theorem unchart_map (f : R →ₐ[ℂ] S) (q : Aff d R) :
    spaceMap f (c.app.symm q) = c.app.symm (affMap f q) := by
  apply c.app.injective
  simp only [← c.natural, Equiv.apply_symm_apply]

def action : Action d where
  act g q := c.app (act g (c.app.symm q))
  identity q := by
    rw [← Equiv.eq_symm_apply]
    apply Prod.ext
    · exact scale_one _
    · funext i; simp [act]
  mult g h q := by
    rw [Equiv.symm_apply_apply]
    apply congrArg c.app
    apply Prod.ext
    · exact scale_mul _ _ _
    · funext i; simp [act,mul_assoc]
  natural f g q := by
    rw [c.natural, ← unchart_map]
    apply congrArg c.app
    apply Prod.ext
    · exact scale_map _ _ _
    · funext i; exact map_mul f _ _

theorem act_chart (g : GroupT d R) (q : Space d R) :
    (action c).act g (c.app q) = c.app (act g q) := by simp [action]

end Torus.Cubic
