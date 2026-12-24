module

public import Torus.Cubic.Point

/-! # Cancellation in terms of actual polynomial rings -/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open MvPolynomial

variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

def mapX (φ : R →ₐ[ℂ] S) (p : Point R × R) := (p.1.map φ,φ p.2)
def mapY (φ : R →ₐ[ℂ] S) (p : (Fin 4 → R) × R) := (φ ∘ p.1,φ p.2)

def Xgen : Point (Polynomial A) × Polynomial A :=
  (generic.map Polynomial.CAlgHom,Polynomial.X)
def Ygen : (Fin 4 → Cylinder.D) × Cylinder.D := (![X 0,X 1,X 2,X 3],X 4)

def Xeval (p : Point R × R) : Polynomial A →ₐ[ℂ] R := Polynomial.aevalTower p.1.eval p.2
def Yeval (p : (Fin 4 → R) × R) : Cylinder.D →ₐ[ℂ] R :=
  aeval ![p.1 0,p.1 1,p.1 2,p.1 3,p.2]

theorem Xeval_gen (p : Point R × R) : mapX (Xeval p) Xgen = p := by
  ext <;> simp [mapX,Xeval,Xgen,Point.map,Point.eval,generic]

theorem Yeval_gen (p : (Fin 4 → R) × R) : mapY (Yeval p) Ygen = p := by
  apply Prod.ext
  · funext i; fin_cases i <;> exact aeval_X _ _
  · exact aeval_X _ _

theorem IsoFive.ring (J : IsoFive) : Nonempty (Cylinder.D ≃ₐ[ℂ] Polynomial A) := by
  let g := Yeval (J.app Xgen)
  let h := Xeval (J.app.symm Ygen)
  have he : mapX (g.comp h) Xgen = Xgen := by
    change mapX g (mapX h Xgen) = _
    apply J.app.injective
    dsimp only [h]
    rw [Xeval_gen,mapX,← J.natural,Equiv.apply_symm_apply]
    exact Yeval_gen _
  have hf : mapY (h.comp g) Ygen = Ygen := by
    change mapY h (mapY g Ygen) = _
    dsimp only [g]
    rw [Yeval_gen]
    change (h ∘ (J.app Xgen).1,h (J.app Xgen).2) = _
    rw [J.natural]
    change J.app (mapX h Xgen) = _
    dsimp only [h]
    rw [Xeval_gen,Equiv.apply_symm_apply]
  refine ⟨AlgEquiv.ofAlgHom g h ?_ ?_⟩
  · apply Polynomial.algHom_ext'
    · apply Ring3.hom_ext
      · intro i
        fin_cases i
        · exact congrArg (fun q => q.1.x) he
        · exact congrArg (fun q => q.1.y) he
        · exact congrArg (fun q => q.1.z) he
        · exact congrArg (fun q => q.1.u) he
      · exact congrArg (fun q => q.1.t) he
    · exact congrArg Prod.snd he
  · apply algHom_ext
    intro i
    fin_cases i
    · exact congrArg (fun q => q.1 0) hf
    · exact congrArg (fun q => q.1 1) hf
    · exact congrArg (fun q => q.1 2) hf
    · exact congrArg (fun q => q.1 3) hf
    · exact congrArg Prod.snd hf

theorem polynomial_cylinder : Nonempty (MvPolynomial (Fin 5) ℂ ≃ₐ[ℂ] Polynomial A) :=
  cylinder.elim IsoFive.ring

end Torus.Cubic
