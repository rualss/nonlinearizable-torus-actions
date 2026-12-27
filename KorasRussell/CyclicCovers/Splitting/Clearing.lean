module

public import KorasRussell.CyclicCovers.Splitting.Generic

/-! # Clearing the coefficients of a generic unit and its inverse -/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (clear_fraction_polynomial)

namespace KorasRussell.PolynomialCover.Splitting

variable {K T : Type*} [Field K] [CommRing T] [IsDomain T] [Algebra K T] (Q : K[X]) (g : T[X])

/-- Every element of the generic ring has a common scalar denominator. -/
theorem clear_generic (x : GenericCover Q g) :
    ∃ (a : T) (U : Pullback Q g), a ≠ 0 ∧
      x * genericMap Q g (algebraMap T (Pullback Q g) a) = genericMap Q g U := by
  let ρ := algebraMap T (Pullback Q g)
  let η := genericMap Q g
  obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective x
  induction F using Polynomial.induction_on with
  | C M =>
    obtain ⟨A, a, hn, h⟩ := clear_fraction_polynomial M
    refine ⟨a, AdjoinRoot.of _ A, hn, ?_⟩
    rw [genericMap_scalar, genericMap, AdjoinRoot.map_of, coe_mapRingHom, ← h, _root_.map_mul]
    rfl
  | add F G hF hG =>
    obtain ⟨a, U, ha, hu⟩ := hF
    obtain ⟨b, V, hb, hv⟩ := hG
    refine ⟨a * b, U * ρ b + V * ρ a, mul_ne_zero ha hb, ?_⟩
    rw [_root_.map_add, _root_.map_mul (algebraMap T _), _root_.map_mul η,
      add_mul, ← mul_assoc, hu, mul_comm (η (ρ a)) (η (ρ b)), ← mul_assoc, hv,
      _root_.map_add, _root_.map_mul η, _root_.map_mul η]
  | monomial n M h =>
    obtain ⟨a, U, ha, hu⟩ := h
    refine ⟨a, U * AdjoinRoot.root _, ha, ?_⟩
    rw [pow_succ, ← mul_assoc, _root_.map_mul, mul_right_comm, hu, _root_.map_mul η,
      AdjoinRoot.mk_X]
    unfold η genericMap
    rw [AdjoinRoot.map_root]

/-- Every generic unit is an integral divisor of a nonzero scalar
divided by another scalar. -/
theorem generic_unit_lift (hQ : 0 < Q.natDegree) (x : (GenericCover Q g)ˣ) :
    ∃ (a c : T) (U : Pullback Q g), a ≠ 0 ∧ c ≠ 0 ∧
      U ∣ algebraMap T (Pullback Q g) c ∧
      x.val * genericMap Q g (algebraMap T (Pullback Q g) a) = genericMap Q g U := by
  obtain ⟨a, U, ha, hu⟩ := clear_generic Q g x.val
  obtain ⟨b, V, hb, hv⟩ := clear_generic Q g x⁻¹.val
  refine ⟨a, a*b, U, ha, mul_ne_zero ha hb, ⟨V, ?_⟩, hu⟩
  apply genericMap_injective Q g hQ
  rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, ← hu, ← hv,
    mul_mul_mul_comm x.val, Units.mul_inv, one_mul]

end KorasRussell.PolynomialCover.Splitting
