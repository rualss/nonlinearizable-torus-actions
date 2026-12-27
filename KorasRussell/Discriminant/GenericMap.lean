module

public import KorasRussell.Discriminant.GenericDefinitions
public import KorasRussell.Discriminant.Splitting
public import KorasRussell.CyclicCovers.Splitting.ScalarDivisors

/-! # Integral representatives of units on the generic double cover -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] (P : T[X])

def genericInclusion : Double P →+* GenericDouble P where
  toFun U := ⟨U.re.map (algebraMap T _), U.im.map (algebraMap T _)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

theorem genericInclusion_scalar (c : T) :
    genericInclusion P (algebraMap T (Double P) c) =
      algebraMap (FractionRing T) (GenericDouble P) (algebraMap T _ c) := by
  change genericInclusion P (algebraMap T[X] (Double P) (C c)) =
    algebraMap (FractionRing T)[X] (GenericDouble P) (C _)
  apply QuadraticAlgebra.ext
  · exact map_C _
  · exact Polynomial.map_zero _

theorem genericInclusion_norm (U : Double P) :
    (genericInclusion P U).norm = U.norm.map (algebraMap T (FractionRing T)) := by
  rw [norm_formula, norm_formula, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_pow]
  rfl

variable [IsDomain T]

omit [IsDomain T] in
theorem genericInclusion_injective : Function.Injective (genericInclusion P) := by
  intro U V he
  have hi := Polynomial.map_injective _ (IsFractionRing.injective T (FractionRing T))
  exact QuadraticAlgebra.ext (hi (congrArg QuadraticAlgebra.re he)) (hi (congrArg QuadraticAlgebra.im he))

theorem integral_representative (W : GenericDouble P) :
    ∃ (c : T) (U : Double P), c ≠ 0 ∧
      W * genericInclusion P (algebraMap T (Double P) c) = genericInclusion P U := by
  obtain ⟨M, a, ha, hM⟩ := clear_fraction_polynomial W.re
  obtain ⟨N, b, hb, hN⟩ := clear_fraction_polynomial W.im
  let ρ := algebraMap T (FractionRing T)
  refine ⟨a * b, ⟨M * C b, N * C a⟩, mul_ne_zero ha hb, ?_⟩
  rw [genericInclusion_scalar]
  change W * algebraMap (FractionRing T)[X] (GenericDouble P) (C (ρ (a * b))) = _
  apply QuadraticAlgebra.ext
  · rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      mul_zero, add_zero]
    change W.re * C (ρ (a*b)) = (M * C b).map ρ
    rw [_root_.map_mul, _root_.map_mul, Polynomial.map_mul, map_C, ← hM, mul_assoc]
  · rw [QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im,
      mul_zero, zero_add, mul_zero, add_zero]
    change W.im * C (ρ (a*b)) = (N * C a).map ρ
    rw [mul_comm a, _root_.map_mul, _root_.map_mul, Polynomial.map_mul, map_C, ← hN, mul_assoc]

theorem generic_divisor (W : (GenericDouble P)ˣ) :
    ∃ (c a : T) (U : Double P), c ≠ 0 ∧ a ≠ 0 ∧ U ∣ algebraMap T (Double P) a ∧
      W.val * genericInclusion P (algebraMap T (Double P) c) = genericInclusion P U := by
  obtain ⟨c, U, hc, hu⟩ := integral_representative P W.val
  obtain ⟨d, V, hd, hv⟩ := integral_representative P W⁻¹.val
  refine ⟨c,c*d,U,hc,mul_ne_zero hc hd,⟨V, genericInclusion_injective P ?_⟩,hu⟩
  rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, ← hu, ← hv,
    mul_mul_mul_comm W.val, Units.mul_inv, one_mul]

end KorasRussell.Discriminant
