module

public import Torus.Cubic.Stable
public import Torus.Cubic.Kernel

/-! # The cubic hypersurface as a functor of points -/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open MvPolynomial Ring3

@[ext] structure Point (R : Type) [CommRing R] where
  x : R
  y : R
  z : R
  u : R
  t : R
  eqn : t^3 = branch x y z u

variable {R S : Type} [CommRing R] [CommRing S]

def origin (R : Type) [CommRing R] : Point R := ⟨0,0,0,0,0,by simp [branch]⟩

variable [Algebra ℂ R] [Algebra ℂ S]

def Point.map (φ : R →ₐ[ℂ] S) (p : Point R) : Point S :=
  ⟨φ p.x,φ p.y,φ p.z,φ p.u,φ p.t,by
    simpa only [branch,vv,ww,pp,map_add,map_pow,map_mul,map_sub] using congrArg φ p.eqn⟩

def generic : Point A where
  x := incl f (X 0)
  y := incl f (X 1)
  z := incl f (X 2)
  u := incl f (X 3)
  t := Ring3.t f
  eqn := by
    rw [t_cube]
    change incl f (branch (X 0) (X 1) (X 2) (X 3)) = _
    simp only [branch,vv,ww,pp,map_add,map_pow,map_mul,map_sub]

def Point.eval (p : Point R) : A →ₐ[ℂ] R :=
  Ring3.eval (aeval ![p.x,p.y,p.z,p.u]) p.t (by
    change p.t^3 = aeval ![p.x,p.y,p.z,p.u] (branch (X 0) (X 1) (X 2) (X 3))
    simp [p.eqn,branch,vv,ww,pp])

@[simp] theorem map_eval (p : Point R) : generic.map p.eval = p := by
  ext <;> simp [generic,Point.map,Point.eval]

structure IsoFour where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Point R ≃ (Fin 4 → R)
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (p : Point R), φ ∘ app p = app (p.map φ)

theorem no_four : ¬ Nonempty IsoFour := by
  rintro ⟨J⟩
  let v : Fin 4 → B := X
  let g : B →ₐ[ℂ] A := aeval (J.app generic)
  let h := (J.app.symm v).eval
  have hh : generic.map (g.comp h) = generic := by
    change (generic.map h).map g = _
    apply J.app.injective
    rw [← J.natural]
    dsimp only [h]
    rw [map_eval,Equiv.apply_symm_apply]
    exact funext fun i => aeval_X _ _
  have hg : h ∘ (g ∘ v) = v := by
    rw [show g ∘ v = J.app generic from funext fun i => aeval_X _ _,J.natural]
    dsimp only [h]
    rw [map_eval,Equiv.apply_symm_apply]
  apply not_polynomial
  refine ⟨AlgEquiv.ofAlgHom g h ?_ (algHom_ext (fun i => congrFun hg i))⟩
  apply Ring3.hom_ext
  · intro i
    fin_cases i
    · exact congrArg Point.x hh
    · exact congrArg Point.y hh
    · exact congrArg Point.z hh
    · exact congrArg Point.u hh
  · exact congrArg Point.t hh

namespace Cylinder

/-- Pullback of a five-variable polynomial automorphism on points. -/
def pull (j : D ≃ₐ[ℂ] D) (v : Fin 5 → R) (i : Fin 5) : R := aeval v (j (X i))

theorem eval_pull (j : D ≃ₐ[ℂ] D) (v : Fin 5 → R) (b : D) :
    aeval (pull j v) b = aeval v (j b) := by
  have e : aeval (pull j v) = (aeval v).comp j.toAlgHom :=
    algHom_ext fun i => aeval_X _ _
  exact DFunLike.congr_fun e b

theorem pull_symm (j : D ≃ₐ[ℂ] D) (v : Fin 5 → R) : pull j.symm (pull j v) = v := by
  funext i
  rw [pull,eval_pull,AlgEquiv.apply_symm_apply,aeval_X]

theorem pull_map (φ : R →ₐ[ℂ] S) (j : D ≃ₐ[ℂ] D) (v : Fin 5 → R) :
    φ ∘ pull j v = pull j (φ ∘ v) := by
  have e : φ.comp (aeval v) = aeval (φ ∘ v) := by
    apply algHom_ext
    intro i
    simp
  exact funext fun i => DFunLike.congr_fun e (j (X i))

def vec (p : Point R × R) := ![p.1.x,p.1.y,p.1.z,p.1.u,p.2]
def splice (q : (Fin 4 → R) × R) := ![q.1 0,(q.1 1)^3,q.1 2,q.1 3,q.2]

theorem eval_F (v : Fin 5 → R) :
    aeval v F = branch (v 0) (v 1) (v 2) (v 3) := by
  simp [F,branch,x,y,z,u,ww,vv,pp]

variable (j : D ≃ₐ[ℂ] D) (hj : j y = F)

def toFive (p : Point R × R) : (Fin 4 → R) × R :=
  let v := pull j (vec p)
  (![v 0,p.1.t,v 2,v 3],v 4)

include hj in
theorem splice_five (p : Point R × R) : splice (toFive j p) = pull j (vec p) := by
  funext i
  fin_cases i
  · rfl
  · change p.1.t^3 = aeval (vec p) (j y)
    rw [hj,eval_F,p.1.eqn]; rfl
  · rfl
  · rfl
  · rfl

def fromFive (hj : j y = F) (q : (Fin 4 → R) × R) : Point R × R :=
  let v := pull j.symm (splice q)
  (⟨v 0,v 1,v 2,v 3,q.1 1,by
    rw [← eval_F]
    dsimp only [v]
    rw [eval_pull,← hj,AlgEquiv.symm_apply_apply]
    exact (aeval_X (splice q) (1 : Fin 5)).symm⟩,v 4)

def five (hj : j y = F) : Point R × R ≃ (Fin 4 → R) × R where
  toFun := toFive j
  invFun := fromFive j hj
  left_inv p := by
    have e : pull j.symm (splice (toFive j p)) = vec p := by rw [splice_five j hj, pull_symm]
    ext <;> simp only [fromFive,e] <;> rfl
  right_inv q := by
    have e : vec (fromFive j hj q) = pull j.symm (splice q) := by
      funext i
      fin_cases i <;> rfl
    dsimp only [toFive]
    rw [e,show pull j (pull j.symm (splice q)) = splice q from pull_symm j.symm _]
    refine Prod.ext ?_ rfl
    funext i
    fin_cases i <;> rfl

theorem five_map (hj : j y = F) (φ : R →ₐ[ℂ] S) (p : Point R × R) :
    (φ ∘ (five j hj p).1,φ (five j hj p).2) = five j hj (p.1.map φ,φ p.2) := by
  have e : vec (p.1.map φ,φ p.2) = φ ∘ vec p := by funext i; fin_cases i <;> rfl
  change (φ ∘ (toFive j p).1,φ (toFive j p).2) = toFive j (p.1.map φ,φ p.2)
  unfold toFive
  rw [e,← pull_map]
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

end Cylinder

structure IsoFive where
  app : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Point R × R ≃ (Fin 4 → R) × R
  natural : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (p : Point R × R), (φ ∘ (app p).1,φ (app p).2) = app (p.1.map φ,φ p.2)

theorem cylinder : Nonempty IsoFive := by
  obtain ⟨j,hj⟩ := Cylinder.coordinate
  exact ⟨⟨Cylinder.five j hj, Cylinder.five_map j hj⟩⟩

end Torus.Cubic
