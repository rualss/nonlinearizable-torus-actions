module

public import KorasRussell.Deformations.FirstOrder
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# A single variable for the modification

The inclusion from the ambient polynomial ring sends y to
y + x^(N-d)s. Its extension property requires just divisibility
of the equation by x^N. Regularity of the image of x gives uniqueness.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open Polynomial

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (p q d : ℕ) (Q : Trio k) (N : ℕ)

abbrev OneCylinder := Polynomial (Base p q d Q)

def inclusion : Ambient k →ₐ[k] OneCylinder p q d Q :=
  MvPolynomial.aeval ![C (x p q d Q), C (y p q d Q) + C (x p q d Q)^(N-d)*X,
    C (z p q d Q), C (t p q d Q)]

@[simp] theorem inc_x : inclusion p q d Q N (MvPolynomial.X 0) = C (x p q d Q) :=
  MvPolynomial.aeval_X _ _
@[simp] theorem inc_y : inclusion p q d Q N (MvPolynomial.X 1) =
    C (y p q d Q) + C (x p q d Q)^(N-d)*X := MvPolynomial.aeval_X _ _
@[simp] theorem inc_z : inclusion p q d Q N (MvPolynomial.X 2) = C (z p q d Q) :=
  MvPolynomial.aeval_X _ _
@[simp] theorem inc_t : inclusion p q d Q N (MvPolynomial.X 3) = C (t p q d Q) :=
  MvPolynomial.aeval_X _ _

theorem inc_equation (hN : d ≤ N) :
    inclusion p q d Q N (equation p q d Q) = C (x p q d Q)^N*X := by
  let i := CAlgHom (R := k) (A := Base p q d Q)
  have he := mapped_relation (R := OneCylinder p q d Q) Q p q d i
  rw [equation_map (R := OneCylinder p q d Q) p q d Q (inclusion p q d Q N),inc_x,inc_y,inc_z,inc_t,form,mul_add,← mul_assoc _ _ X,
    ← pow_add,Nat.add_sub_of_le hN]
  rw [← add_assoc]
  exact add_eq_right.mpr he

variable {p q d Q N}

theorem extend_inclusion (hN : d ≤ N) (f : Ambient k →ₐ[k] R)
    (hf : f (MvPolynomial.X 0)^N ∣ f (equation p q d Q)) :
    ∃ F : OneCylinder p q d Q →ₐ[k] R, F.comp (inclusion p q d Q N) = f := by
  obtain ⟨s,hs⟩ := hf
  let a := f (MvPolynomial.X 0)
  let b := f (MvPolynomial.X 1)
  let c := f (MvPolynomial.X 2)
  let v := f (MvPolynomial.X 3)
  have he : form p q d Q a (b-a^(N-d)*s) c v = 0 := by
    rw [equation_map,form] at hs
    rw [form,mul_sub,← mul_assoc _ _ s,← pow_add,Nat.add_sub_of_le hN]
    unfold a b c v
    linear_combination hs
  let i := lift _ _ _ _ _ _ _ _ he
  refine ⟨aevalTower i s,?_⟩
  apply MvPolynomial.algHom_ext
  intro j
  fin_cases j <;> simp [i,a,b,c,v]

theorem inclusion_ext (hN : d ≤ N) {F G : OneCylinder p q d Q →ₐ[k] R}
    (h : F.comp (inclusion p q d Q N) = G.comp (inclusion p q d Q N))
    (hr : IsLeftRegular (G (C (x p q d Q)))) : F = G := by
  have H (a : Ambient k) := DFunLike.congr_fun h a
  have hx := H (MvPolynomial.X 0)
  have hy := H (MvPolynomial.X 1)
  have hz := H (MvPolynomial.X 2)
  have ht := H (MvPolynomial.X 3)
  have hg := H (equation p q d Q)
  simp only [AlgHom.comp_apply,inc_equation _ _ _ _ _ hN,inc_x,inc_y,inc_z,inc_t,map_add,
    map_mul,map_pow] at hx hy hz ht hg
  rw [hx] at hg
  have hs : F X = G X := hr.pow N hg
  rw [hx,hs] at hy
  exact Polynomial.algHom_ext' (hom_ext p q d Q hx (add_right_cancel hy) hz ht) hs

theorem inc_regular (Q : Trio k) (p q d : ℕ) (hq : 0 < q) (hd : 0 < d) :
    IsLeftRegular (C (x p q d Q)) := by
  intro f g h
  change C (x p q d Q)*f = C (x p q d Q)*g at h
  ext i
  apply (regular p q d Q hq hd).left
  simpa only [coeff_C_mul] using congrArg (fun w : OneCylinder p q d Q => w.coeff i) h

end KorasRussell.Deformations
