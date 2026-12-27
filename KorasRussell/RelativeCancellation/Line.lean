module

public import Mathlib.Algebra.Ring.Hom.InjSurj
public import KorasRussell.RelativeCancellation.ClosedLine

/-!
# Relative cancellation in dimension one

Over a factorial domain R containing the rationals, an R-algebra A becomes
a polynomial line as soon as one of its finite polynomial extensions is a
polynomial algebra of the corresponding dimension over R. The assumptions
on A are just those of a commutative R-algebra.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

universe u

variable {R A : Type u} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]
    [CommRing A] [Algebra R A]

/-- A ring sitting under a polynomial extension embeds as the constants
of that extension, then into the given ambient polynomial algebra. -/
def baseEmbedding {σ τ : Type*}
    (e : MvPolynomial σ A ≃ₐ[R] MvPolynomial τ R) : A →ₐ[R] MvPolynomial τ R :=
  e.toAlgHom.comp (IsScalarTower.toAlgHom R A (MvPolynomial σ A))

omit [UniqueFactorizationMonoid R] [Algebra ℚ R] [IsDomain R] in
theorem baseEmbedding_apply {σ τ : Type*}
    (e : MvPolynomial σ A ≃ₐ[R] MvPolynomial τ R) (a : A) :
    baseEmbedding e a = e (C a) := rfl

omit [UniqueFactorizationMonoid R] [Algebra ℚ R] [IsDomain R] in
theorem baseEmbedding_injective {σ τ : Type*}
    (e : MvPolynomial σ A ≃ₐ[R] MvPolynomial τ R) :
    Function.Injective (baseEmbedding e) :=
  e.injective.comp (C_injective σ A)

omit [UniqueFactorizationMonoid R] [Algebra ℚ R] in
theorem base_closed {σ τ : Type*} (e : MvPolynomial σ A ≃ₐ[R] MvPolynomial τ R) :
    FactorClosed (baseEmbedding e).range := by
  have : IsDomain A := Function.Injective.isDomain _ (baseEmbedding_injective e)
  intro x y hxy h
  obtain ⟨a, ha⟩ := h
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  have he : x*y = C a := e.injective ((map_mul e x y).trans ha.symm)
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hxy
  have hx' : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have hy' : y ≠ 0 := fun h => hy (by rw [h, map_zero])
  have ht := totalDegree_mul_of_isDomain hx' hy'
  rw [he, totalDegree_C, eq_comm, Nat.add_eq_zero_iff] at ht
  exact ⟨⟨_, congrArg e (totalDegree_eq_zero_iff_eq_C.mp ht.1).symm⟩,
         ⟨_, congrArg e (totalDegree_eq_zero_iff_eq_C.mp ht.2).symm⟩⟩

omit [UniqueFactorizationMonoid R] [Algebra ℚ R] in
theorem base_trdeg {σ τ : Type} [Fintype σ] [Fintype τ]
    (e : MvPolynomial σ A ≃ₐ[R] MvPolynomial τ R) (h : Fintype.card τ = Fintype.card σ + 1) :
    Algebra.trdeg R A = 1 := by
  have : IsDomain A := Function.Injective.isDomain _ (baseEmbedding_injective e)
  have : FaithfulSMul R A := by
    apply (faithfulSMul_iff_algebraMap_injective R A).mpr
    intro x y hxy
    have hh := congrArg (baseEmbedding e) hxy
    rw [AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq] at hh
    exact C_injective _ _ hh
  have he := e.trdeg_eq
  rw [← trdeg_add_eq R A, MvPolynomial.trdeg_of_isDomain, MvPolynomial.trdeg_of_isDomain,
    Cardinal.mk_fintype, Cardinal.mk_fintype, h, Cardinal.lift_natCast,
    Cardinal.lift_natCast, Nat.cast_add, Nat.cast_one, add_comm _ (1 : Cardinal)] at he
  exact (Cardinal.add_nat_inj _).mp he

/-- Relative cancellation over a factorial rational algebra for arbitrary finite
index types. -/
theorem cancelLineOfCard {σ τ : Type} [Fintype σ] [Fintype τ]
    (e : MvPolynomial σ A ≃ₐ[R] MvPolynomial τ R) (h : Fintype.card τ = Fintype.card σ + 1) :
    Nonempty (Polynomial R ≃ₐ[R] A) := by
  let f := baseEmbedding e
  let g := AlgEquiv.ofInjective f (baseEmbedding_injective e)
  have ht := g.trdeg_eq.symm.trans (base_trdeg e h)
  obtain ⟨t, hbij⟩ := closedLine f.range ht (base_closed e)
  exact ⟨(AlgEquiv.ofBijective _ hbij).trans g.symm⟩

/-- Stable polynomiality of a relative line over a factorial rational algebra. -/
theorem cancelLine (n : ℕ)
    (h : Nonempty (MvPolynomial (Fin n) A ≃ₐ[R] MvPolynomial (Fin (n+1)) R)) :
    Nonempty (Polynomial R ≃ₐ[R] A) := by
  obtain ⟨e⟩ := h
  exact cancelLineOfCard e (by simp)

end KorasRussell.Relative
