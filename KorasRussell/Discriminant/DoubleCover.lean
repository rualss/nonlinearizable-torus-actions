module

public import KorasRussell.CyclicCovers.Intrinsic
public import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# The polynomial double cover

Mathlib's quadratic algebra records the unique two coefficients of a
polynomial in the new generator. We compare this representation with the
principal quotient used for universal factoriality.
-/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Discriminant

/-- The extension with generator `u` satisfying `u²=P`. -/
abbrev Double {R : Type*} [CommRing R] (P : R) := QuadraticAlgebra R P 0

section Comparison

variable {R : Type*} [CommRing R] (P : R)

def toDouble : AdjoinRoot (X ^ 2 - C P) →ₐ[R] Double P :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) QuadraticAlgebra.omega (by
    simp [QuadraticAlgebra.omega_pow_two_eq_add, Algebra.smul_def])

def fromDouble : Double P →ₐ[R] AdjoinRoot (X ^ 2 - C P) :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root _, by
    rw [zero_smul, add_zero, Algebra.smul_def, mul_one, ← pow_two]
    have h := AdjoinRoot.eval₂_root (X ^ 2 - C P)
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    exact h⟩

@[simp] theorem fromDouble_omega :
    fromDouble P QuadraticAlgebra.omega = AdjoinRoot.root _ := by
  simp [fromDouble]

@[simp] theorem toDouble_root :
    toDouble P (AdjoinRoot.root _) = QuadraticAlgebra.omega :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The quadratic algebra is the quotient by the ordinary monic equation. -/
def doubleEquiv : AdjoinRoot (X ^ 2 - C P) ≃ₐ[R] Double P :=
  AlgEquiv.ofAlgHom (toDouble P) (fromDouble P)
    (by apply QuadraticAlgebra.algHom_ext; simp)
    (by apply AdjoinRoot.algHom_ext; simp)

end Comparison

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

/-- Transfer the domain, unique factorization and constant-unit conclusions
of the intrinsic polynomial cover. -/
theorem double_of_pullback (x : B) (α : K)
    (h : IsDomain (Pullback (X ^ 2 + C α) x) ∧
      UniqueFactorizationMonoid (Pullback (X ^ 2 + C α) x) ∧
      (∀ a : Pullback (X ^ 2 + C α) x, IsUnit a ↔
        ∃ c : K, c ≠ 0 ∧ algebraMap K (Pullback (X ^ 2 + C α) x) c = a)) :
    IsDomain (Double (x - algebraMap K B α)) ∧
      UniqueFactorizationMonoid (Double (x - algebraMap K B α)) ∧
      ∀ a : Double (x - algebraMap K B α), IsUnit a →
        ∃ c : K, c ≠ 0 ∧ algebraMap K (Double (x - algebraMap K B α)) c = a := by
  have he : (X ^ 2 + C α).map (algebraMap K B) - C x = X ^ 2 - C (x - algebraMap K B α) := by
    rw [Polynomial.map_add, Polynomial.map_pow, map_X, map_C, map_sub]
    ring
  unfold Pullback at h
  rw [he] at h
  obtain ⟨hd, hf, hu⟩ := h
  let e := (doubleEquiv (x - algebraMap K B α)).restrictScalars K
  refine ⟨Function.Injective.isDomain e.symm e.symm.injective,
    e.toMulEquiv.uniqueFactorizationMonoid hf, fun a ha ↦ ?_⟩
  obtain ⟨c, hc, hca⟩ := (hu _).mp (ha.map e.symm)
  exact ⟨c, hc, by rw [← e.commutes, hca, e.apply_symm_apply]⟩

/-- Every double cover of a polynomial presentation of the cylinder has
the three properties required by the norm argument below. -/
theorem double_cover [IsAlgClosed K] (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] B)
    {x : B} (he : e (marked K p q d k) = x) (α : K) :
    IsDomain (Double (x - algebraMap K B α)) ∧
      UniqueFactorizationMonoid (Double (x - algebraMap K B α)) ∧
      ∀ a : Double (x - algebraMap K B α), IsUnit a →
        ∃ c : K, c ≠ 0 ∧ algebraMap K (Double (x - algebraMap K B α)) c = a := by
  have hQ : X ^ 2 + C α ≠ 0 := (monic_X_pow_add_C _ (by decide : (2 : ℕ) ≠ 0)).ne_zero
  have h := pullback_of_equiv p q d k e he (X ^ 2 + C α) hp hc hd hQ
  exact double_of_pullback x α ⟨h.1, h.2.1, h.2.2.1⟩

end KorasRussell.Discriminant
