module

public import KorasRussell.Cylinders.Coordinates.KernelAxis
public import KorasRussell.Cylinders.Linear.SpecialFibre

/-!
# The polynomial visible on the cusp

A marked plane kernel supplies a scalar polynomial in the normalization
parameter. If one invariant has nonconstant residue, the second axis has
degree at least two there. The gap at order one is essential.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear
open KorasRussell.LND

namespace KorasRussell.Cylinders.Coordinates

universe u

variable {k A N : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing N] [Algebra k N]

theorem marked_pair (S : Subalgebra k A) (e : k[X][X] ≃ₐ[k] S) {x : A}
    (hx : (e (C X)).val = x) : S ≤ Algebra.adjoin k {x,(e X).val} := by
  let T := Algebra.adjoin k {x,(e X).val}
  let ψ := S.val.comp e.toAlgHom
  have he : ψ.comp (CAlgHom (R := k) (A := k[X])) = aeval x :=
    Polynomial.algHom_ext (hx.trans (aeval_X x).symm)
  have hc : x ∈ T := Algebra.subset_adjoin (by simp)
  have hu : ψ X ∈ T := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  intro a ha
  obtain ⟨P,hP⟩ := e.surjective (⟨a,ha⟩ : S)
  have hm : ψ P ∈ T := by
    clear hP
    induction P using Polynomial.induction_on with
    | C t =>
      change (ψ.comp (CAlgHom (R := k) (A := k[X]))) t ∈ T
      rw [he]
      exact parameter_mem T hc _
    | add f g hf hg => rw [map_add]; exact T.add_mem hf hg
    | monomial n c ih =>
      rw [pow_succ,← mul_assoc,map_mul]
      exact T.mul_mem ih hu
  exact (show ψ P = a from congrArg Subtype.val hP) ▸ hm

theorem cusp_polynomial {p q d : ℕ} (h : 0 < d) {ε : k} (hε : ε ^ q = -1)
    {f : KR k p q d} (hf : f ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d}) :
    ∃ U : k[X], specialMap p h hε f = aeval (MvPolynomial.X 0 : Plane k) U := by
  let ρ := specialMap p h hε
  let S := Algebra.adjoin k {(MvPolynomial.X 0 : Plane k)}
  have hp : MvPolynomial.X 0 ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have he : Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d} ≤ S.comap ρ := by
    apply Algebra.adjoin_le
    intro a ha
    change ρ a ∈ S
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · rw [show ρ (KR.x k p q d) = 0 from KR.lift_x _ _ _ _ _ _ _ _ _]
      exact S.zero_mem
    · rw [show ρ (KR.z k p q d) = MvPolynomial.X 0^q from KR.lift_z _ _ _ _ _ _ _ _ _]
      exact S.pow_mem hp _
    · rw [show ρ (KR.t k p q d) = MvPolynomial.C ε * MvPolynomial.X 0^p from
        KR.lift_t _ _ _ _ _ _ _ _ _]
      exact S.mul_mem (S.algebraMap_mem _) (S.pow_mem hp _)
  obtain ⟨P,hP⟩ := Algebra.adjoin_mem_exists_aeval k _ (show ρ f ∈ S from he hf)
  exact ⟨P,hP.symm⟩

theorem cusp_degree [IsDomain N] {ρ : A →ₐ[k] N} {x f u : A} {l : N} {U : k[X]}
    (hs : Exceptional ρ x l) (hu : ρ u = aeval l U)
    (hf : f ∈ Algebra.adjoin k {x,u}) (h₀ : ∀ c : k, ¬ x ∣ f - algebraMap k A c) :
    2 ≤ U.natDegree := by
  by_contra! h
  have he := eq_X_add_C_of_natDegree_le_one (show U.natDegree ≤ 1 by omega)
  rw [he,map_add,map_mul,aeval_C,aeval_C,aeval_X] at hu
  have hd : l ∣ algebraMap k N (U.coeff 1) := by
    apply hs.gap (u - algebraMap k A (U.coeff 0))
    rw [map_sub,ρ.commutes,hu,add_sub_cancel_right,mul_comm]
  have hz : U.coeff 1 = 0 := by
    by_contra h₁
    exact hs.prime.not_isUnit (isUnit_of_dvd_unit hd
      ((isUnit_iff_ne_zero.mpr h₁).map _))
  rw [hz,map_zero,zero_mul,zero_add] at hu
  obtain ⟨P,v,_,hP⟩ := parameter_reduction hf
  apply h₀ (P.eval (U.coeff 0))
  rw [← hs.kernel,map_sub,hP,map_add,map_mul,(hs.kernel _).mpr (dvd_refl _),zero_mul,
    add_zero,← aeval_algHom_apply,hu,aeval_algebraMap_apply,coe_aeval_eq_eval,
    ρ.commutes,sub_self]

end KorasRussell.Cylinders.Coordinates
