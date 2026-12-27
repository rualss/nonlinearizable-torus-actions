module

public import KorasRussell.Cylinders.Linear.AxisObstruction
public import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Consequences of a base element being a coordinate on its cylinder

Taking a scalar level of the proposed coordinate gives an equivalence
after one polynomial extension. In particular each base level is an
integral factorial ring.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Coordinates

variable {k A T : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing T] [Algebra k T]
variable {φ : A[X] ≃ₐ[k] T[X]} {f : A}

theorem coordinate_level (h : φ (C f) = X) (c : k) :
    φ (C (f - algebraMap k A c)) = X - C (algebraMap k T c) := by
  rw [map_sub,map_sub,h,← Polynomial.algebraMap_apply,φ.commutes,Polynomial.algebraMap_apply]

theorem level_prime [IsDomain A] [IsDomain T] (h : φ (C f) = X) (c : k) :
    Prime (f - algebraMap k A c) :=
  prime_C_iff.mp ((MulEquiv.prime_iff φ).mp
    (by rw [coordinate_level h c]; exact prime_X_sub_C _))

theorem fibre_equiv (h : φ (C f) = X) (c : k) :
    Nonempty (Polynomial (Surface (f-algebraMap k A c)) ≃+* T) := by
  let a := f-algebraMap k A c
  let I := Ideal.span {a}
  let π := Ideal.Quotient.mk I
  have he : RingHom.ker (mapRingHom π) = Ideal.span {C a} := by
    rw [ker_mapRingHom, show RingHom.ker π = I from Ideal.mk_ker]
    unfold I
    rw [Ideal.map_span,Set.image_singleton]
  let e := RingHom.quotientKerEquivOfSurjective (f := mapRingHom π)
    (Polynomial.map_surjective π Ideal.Quotient.mk_surjective)
  let J := Ideal.span {X - C (algebraMap k T c)}
  have hm : J = Ideal.map φ.toRingEquiv.toRingHom (RingHom.ker (mapRingHom π)) := by
    rw [he, Ideal.map_span, Set.image_singleton]
    exact congrArg (fun t : T[X] => Ideal.span {t}) (coordinate_level h c).symm
  exact ⟨e.symm.trans ((Ideal.quotientEquiv _ _ φ.toRingEquiv hm).trans
    (quotientSpanXSubCAlgEquiv _).toRingEquiv)⟩

theorem factorial_fibre [IsDomain T] [UniqueFactorizationMonoid T] [IsNoetherianRing T]
    (h : φ (C f) = X) (c : k) :
    IsDomain (Surface (f-algebraMap k A c)) ∧
      UniqueFactorizationMonoid (Surface (f-algebraMap k A c)) := by
  let R := Surface (f-algebraMap k A c)
  obtain ⟨e⟩ := fibre_equiv h c
  have : IsDomain R[X] := Function.Injective.isDomain e e.injective
  have : IsDomain R := Function.Injective.isDomain (C : R →+* R[X]) C_injective
  have : UniqueFactorizationMonoid R[X] := e.symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsNoetherianRing R[X] := isNoetherianRing_of_surjective _ _ e.symm.toRingHom e.symm.surjective
  have : IsNoetherianRing R := isNoetherianRing_of_surjective _ _ (evalRingHom (0 : R))
    (fun t => ⟨C t, eval_C⟩)
  have := PolynomialCover.coefficient_decomposition R
  have : WfDvdMonoid R := IsNoetherianRing.wfDvdMonoid
  exact ⟨inferInstance,inferInstance⟩

omit [Algebra k A] in
theorem prime_at_point [IsDomain A] [UniqueFactorizationMonoid A]
    (ε : A →+* k) {x : A} (hn : x ≠ 0) (h : ε x = 0) :
    ∃ q, Prime q ∧ q ∣ x ∧ ε q = 0 := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hn rfl).elim
  | h₂ x hx => exact ((hx.map ε).ne_zero h).elim
  | h₃ a b ha hb ih =>
    rw [map_mul] at h
    rcases mul_eq_zero.mp h with h|h
    · exact ⟨b,hb,dvd_mul_right _ _,h⟩
    obtain ⟨q,hq,hd,he⟩ := ih ha h
    exact ⟨q,hq,dvd_mul_of_dvd_right hd _,he⟩

end KorasRussell.Cylinders.Coordinates
