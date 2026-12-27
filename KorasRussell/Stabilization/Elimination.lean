module

public import KorasRussell.Cylinders.Stabilization

/-! # Eliminating the parameter of exponent one -/

@[expose] public section
noncomputable section

namespace KorasRussell

open MvPolynomial

variable (k : Type*) [CommRing k] (p d : ℕ)

/-- The marked polynomial on affine three-space. -/
def axisPolynomial : MvPolynomial (Fin 3) k :=
  -(X 0 + X 0 ^ d * X 1 + X 2 ^ p)

/-- The coordinate map eliminates the variable `t` from the relation. -/
def KR.eliminate : KR k p 1 d →ₐ[k] MvPolynomial (Fin 3) k :=
  KR.lift k p 1 d (X 0) (X 1) (X 2) (axisPolynomial k p d)
    (by rw [pow_one, axisPolynomial, add_neg_cancel])

/-- An equivalence with a polynomial algebra retaining the exact value of `t`. -/
def KR.exponentOne : KR k p 1 d ≃ₐ[k] MvPolynomial (Fin 3) k :=
  let v : Fin 3 → KR k p 1 d := ![KR.x k p 1 d, KR.y k p 1 d, KR.z k p 1 d]
  AlgEquiv.ofAlgHom (KR.eliminate k p d) (aeval v)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i <;> simp [v, KR.eliminate])
    (by
      apply KR.hom_ext
      · simp [v, KR.eliminate]
      · simp [v, KR.eliminate]
      · simp [v, KR.eliminate]
      · simp only [AlgHom.comp_apply, KR.eliminate, KR.lift_t, AlgHom.id_apply,
          axisPolynomial, map_neg, map_add, map_mul, map_pow, aeval_X]
        have h := KR.rel k p 1 d
        rw [pow_one] at h
        exact (neg_eq_of_add_eq_zero_right h))

@[simp] theorem KR.exponentOne_t :
    KR.exponentOne k p d (KR.t k p 1 d) = axisPolynomial k p d :=
  by
    change KR.eliminate k p d (KR.t k p 1 d) = _
    rw [KR.eliminate, KR.lift_t]

/-- Elimination and concatenation of the free coordinates. -/
def KR.exponentOneCylinder (m : ℕ) :
    Cylinder (KR k p 1 d) m ≃ₐ[k] MvPolynomial (Fin (m+3)) k :=
  (mapAlgEquiv (Fin m) (KR.exponentOne k p d)).trans (flatten k m 3)

end KorasRussell
