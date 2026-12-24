module

public import Torus.Tangent
public import Torus.Obstruction

/-! # Obstruction on the fixed locus of the extra sign -/

@[expose] public section

noncomputable section
namespace Torus.Double

open MvPolynomial
variable {e d : ℕ}

theorem LinearChart.eigen (J : LinearChart e d) : Cover.HasEigenCoordinates (F e) := by
  let v := J.slice (generic e)
  let g := v.eval
  let h := (J.slice.symm Four.generic).eval
  have gh : g.comp h = AlgHom.id ℂ (Y e) := by
    have H : (generic e).map (g.comp h) = generic e := by
      apply J.slice.injective
      rw [map_comp]
      dsimp only [h]
      rw [map_eval, ← J.slice_map, Equiv.apply_symm_apply]
      exact Four.map_eval v
    apply Cover.hom_ext
    · intro i
      fin_cases i
      · exact congrArg Double.x H
      · exact congrArg Double.y H
      · exact congrArg Double.z H
      · exact congrArg Double.u H
    · exact congrArg Double.t H
  have hg : h.comp g = AlgHom.id ℂ B := by
    have H : Four.generic.map (h.comp g) = Four.generic := by
      change (Four.generic.map g).map h = _
      dsimp only [g, v, h]
      rw [Four.map_eval, J.slice_map, map_eval, Equiv.apply_symm_apply]
    apply algHom_ext
    intro i
    fin_cases i
    · exact congrArg Four.x H
    · exact congrArg Four.T H
    · exact congrArg Four.Z H
    · exact congrArg Four.U H
  let s : Y e ≃ₐ[ℂ] Y e := QuadraticAlgebra.starAlgEquiv.restrictScalars ℂ
  have hd : (generic e).map s.toAlgHom = (generic e).deck :=
    Double.ext (Cover.star_base _) (Cover.star_base _) (Cover.star_base _)
      (Cover.star_base _) Cover.star_t
  have hv : v.map s.toAlgHom = ⟨v.x,-v.T,v.Z,v.U⟩ :=
    (J.slice_map s.toAlgHom _).trans ((congrArg J.slice hd).trans (J.slice_deck _))
  refine ⟨AlgEquiv.ofAlgHom g h gh hg, fun i => ?_⟩
  change star (g (X i)) = g (X i) ∨ star (g (X i)) = -g (X i)
  simp only [g, Four.eval, aeval_X]
  fin_cases i
  · exact Or.inl (congrArg Four.x hv)
  · exact Or.inr (congrArg Four.T hv)
  · exact Or.inl (congrArg Four.Z hv)
  · exact Or.inl (congrArg Four.U hv)

/-- No polynomial automorphism linearizes the product action. -/
theorem nonlinear (he : 3 ≤ e) (c : Jet.Chart (e+1)) (d : ℕ) :
    ¬ (action c d).Linearizable := by
  intro h
  obtain ⟨J⟩ := linearChart_of_linearizable c h
  exact noncoordinate he ((Cover.reflection (F_nonunit e)).mp J.eigen)

end Torus.Double
