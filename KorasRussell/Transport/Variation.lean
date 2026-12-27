module

public import KorasRussell.Transport.SecondInvariant

/-! # Exact first variations for the middle shift -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable.Perturbation
open Polynomial Jet Quadric

variable {R : Type*} [CommRing R] {p : Surface R} {b ξ ζ bi : R}

theorem aux_expand (p : Surface R) (A b bi ξ ζ r s : R) :
    let q := p.patch.N A b 1
    let u := path p.x ξ r
    let w := path p.z ζ s
    let Q := invariantQ q b u w
    let l := parameterQ q b bi u w
    aux p A b bi ξ ζ r s =
      (u*C q.d - C q.x*w + C b*w*(w-C b)) + l*u*(Q-C (b^2)*u) := by
  intro q u w Q l
  have he : Q-C (b^2)*u = (q.map C).pairing u w := by
    rw [show Q = invariantQ q b u w from rfl, invariantQ_eq, map_pow, add_sub_cancel_right]
  rw [he,aux,first,applyFirst,auxiliary_twist]
  rfl

theorem aux_dot (h : Perturbation p b ξ ζ) (A bi r s : R) :
    let q := p.patch.N A b 1
    let l := parameterQ q b bi (path p.x ξ r) (path p.z ζ s)
    dot (aux p A b bi ξ ζ r s) =
      (ξ*q.d-q.x*ζ + b*ζ*(2*p.z-b)) +
      (-p.y*bi)*(p.x*p.y - 2*b^2*p.x*ξ) - b^2*p.x^2*dot l := by
  intro q l
  have hQ : dot (invariantQ q b (path p.x ξ r) (path p.z ζ s)) = p.y := by
    rw [invariant_dot p A b (head_path _ _ _) (head_path _ _ _), dot_path, dot_path, h.slope]
  have h₀ : eval 0 (invariantQ q b (path p.x ξ r) (path p.z ζ s)) = 0 :=
    invariant_zero p A b (head_path _ _ _) (head_path _ _ _)
  rw [aux_expand]
  change dot (path p.x ξ r*C q.d-C q.x*path p.z ζ s+C b*path p.z ζ s*(path p.z ζ s-C b)
    + l*path p.x ξ r * (invariantQ q b (path p.x ξ r) (path p.z ζ s) -
    C (b^2)*path p.x ξ r)) = _
  have hl : eval 0 l = -p.y*bi := h.parameter_zero A bi r s
  simp only [dot_add,dot_sub,dot_mul,dot_C,eval_C,dot_path,head_path,eval_mul,eval_sub,
    hQ,h₀,hl]
  ring

theorem vary_aux (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A r s : R) :
    dot (aux p A b bi ξ ζ r s) = dot (aux p A b bi ξ ζ 0 0) +
      b*p.x^2*(p.patch.D₁ b*r + p.patch.D₂ b*s) := by
  rw [h.aux_dot, h.aux_dot, parameter_dot, parameter_dot]
  linear_combination b*p.x^2*(p.patch.D₁ b*r + p.patch.D₂ b*s)*hb

/-- The two free second coefficients affect the first variation only
through the same unimodular row. -/
theorem vary_error (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A r s : R) :
    dot (error p A b bi ξ ζ r s) = dot (error p A b bi ξ ζ 0 0) -
      2*p.x^2*p.z*(p.z-b)*(p.patch.D₁ b*r + p.patch.D₂ b*s) := by
  apply ((IsUnit.of_mul_eq_one _ hb).pow 2).mul_right_inj.mp
  rw [mul_sub, h.error_dot hb, h.error_dot hb, h.vary_aux hb]
  ring

/-- A representative of the quotient by Z−b. -/
def residual (p : Surface R) (A b bi ξ ζ : R) : R :=
  -(p.z-b)*p.patch.v*p.y*bi^2 - 2*bi*p.z*dot (aux p A b bi ξ ζ 0 0)

theorem at_collision (h : Perturbation p b ξ ζ) (hb : b*bi=1) (A : R) :
    dot (error p A b bi ξ ζ 0 0) =
      A*bi^2*(p.patch.v-1) + (p.z-b)*residual p A b bi ξ ζ := by
  have h' := h.error_dot hb A 0 0
  have hv : p.patch.v-1 = p.x*p.y := by simp [Surface.patch]
  rw [hv, residual]
  linear_combination bi^2*h' +
    (-2*bi*p.z*(p.z-b)*dot (aux p A b bi ξ ζ 0 0) -
      (b*bi+1)*dot (error p A b bi ξ ζ 0 0))*hb

end KorasRussell.Stable.Perturbation
