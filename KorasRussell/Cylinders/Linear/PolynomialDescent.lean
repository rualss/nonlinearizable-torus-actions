module

public import KorasRussell.Cylinders.Linear.NilDifference
public import KorasRussell.Cylinders.Linear.SimpleRoots
public import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
public import Mathlib.RingTheory.FiniteStability

/-!
# Polynomiality over a parameter by faithfully flat descent

Suppose S is a finite type integral k-algebra, with k algebraically closed
of characteristic zero. Let b take every scalar value with integral general
fibre. A function g algebraic over k[b] belongs to k[b]. On the tensor square
over the parameter ring the two copies of g first agree up to nilpotents.
A simple-root calculation removes the nilpotent difference.
-/

public section
noncomputable section

open scoped TensorProduct

namespace KorasRussell.Cylinders.Linear

universe u

variable {k S : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable [CommRing S] [IsDomain S] [Algebra k S] [Algebra.FiniteType k S] {b g : S}

private theorem tensor_rigidity [Module.FaithfullyFlat (Algebra.adjoin k {b}) S]
    (hb : Transcendental k b) (hg : IsAlgebraic (Algebra.adjoin k {b}) g)
    (hs : ∀ α : k, b ≠ algebraMap k S α)
    (hp : ∃ U : Set k, U.Finite ∧ ∀ α : k, α ∉ U → Prime (b - algebraMap k S α)) :
    g ∈ Algebra.adjoin k {b} := by
  let R := Algebra.adjoin k {b}
  let Z := S ⊗[R] S
  let η : S →ₐ[R] Z := Algebra.TensorProduct.includeLeft
  let ξ : S →ₐ[R] Z := Algebra.TensorProduct.includeRight
  have : HasUniqueDiv R := HasUniqueDiv.of_isTorsionFree k R
  have : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType k R S
  have : Algebra.FiniteType k Z := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType k S) inferInstance
  have he : η b = ξ b := by
    let r : R := ⟨b, Algebra.subset_adjoin (Set.mem_singleton b)⟩
    exact (η.commutes r).trans (ξ.commutes r).symm
  have hr (a : S) (ha : a ≠ 0) : IsLeftRegular (η a) := by
    have hu : IsSMulRegular Z a := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Z)
      (mem_nonZeroDivisors_of_ne_zero ha)
    intro x y h
    apply hu
    change a • x = a • y
    exact (Algebra.smul_def a x).trans (h.trans (Algebra.smul_def a y).symm)
  have hn := nil_difference hb hg hs hp (η.restrictScalars k) (ξ.restrictScalars k) he hr
  have heq := algebraic_rigidity hg η ξ hr hn
  have hu := Algebra.IsEffective.of_faithfullyFlat R S
  obtain ⟨r, hr⟩ := (hu g).mp (sub_eq_zero.mpr heq)
  exact (show (r : S) = g from hr) ▸ r.property

theorem polynomial_descent (hb : Transcendental k b)
    (hu : ∀ α : k, ¬ IsUnit (b - algebraMap k S α))
    (hp : ∃ U : Set k, U.Finite ∧ ∀ α : k, α ∉ U → Prime (b - algebraMap k S α))
    (hg : IsAlgebraic (Algebra.adjoin k {b}) g) :
    ∃ P : Polynomial k, Polynomial.aeval b P = g := by
  have hs (α : k) : b ≠ algebraMap k S α := by
    intro he
    apply hu (α-1)
    rw [he, map_sub, map_one, sub_sub_cancel]
    exact isUnit_one
  have := parameter_faithfully_flat hb hu
  exact Algebra.adjoin_mem_exists_aeval k b (tensor_rigidity hb hg hs hp)

end KorasRussell.Cylinders.Linear
