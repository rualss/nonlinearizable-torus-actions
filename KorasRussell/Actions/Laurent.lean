module

public import KorasRussell.Actions.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Laurent coordinates on the acting torus

A regular function on a split torus vanishes at the generic point if
and only if it vanishes at every complex point. We use a single
localization at the product of all parameters.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions.Laurent
open Torus Torus.Action MvPolynomial

variable {m : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

def den (m : ℕ) : Parameters m := ∏ i, X i

abbrev L (m : ℕ) := Localization.Away (den m)

theorem den_ne (m : ℕ) : den m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_ne_zero _

theorem unit_X (i : Option (Fin m)) : IsUnit (algebraMap (Parameters m) (L m) (X i)) := by
  have h : IsUnit (algebraMap (Parameters m) (L m) (∏ i, X i)) :=
    IsLocalization.Away.algebraMap_isUnit (den m)
  rw [map_prod,IsUnit.prod_iff] at h
  exact h i (Finset.mem_univ _)

def universal (m : ℕ) : GroupT m (L m) :=
  ((unit_X none).unit,fun i => (unit_X (some i)).unit)

def values (g : GroupT m R) (i : Option (Fin m)) : R := ↑(i.elim g.1 g.2)

theorem den_unit (g : GroupT m R) :
    IsUnit ((aeval (R := ℂ) (values g)).toRingHom (den m)) := by
  change IsUnit (aeval (R := ℂ) (values g) (den m))
  rw [den,map_prod,IsUnit.prod_iff]
  intro i _
  rw [aeval_X]
  exact Units.isUnit _

def specialize (g : GroupT m R) : L m →ₐ[ℂ] R where
  __ := IsLocalization.Away.lift (den m) (den_unit g)
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply ℂ (Parameters m) (L m)]
    exact (IsLocalization.Away.lift_eq (S := L m) (den m) (den_unit g)
      (algebraMap ℂ (Parameters m) c)).trans ((aeval (values g)).commutes c)

theorem specialize_base (g : GroupT m R) (f : Parameters m) :
    specialize g (algebraMap (Parameters m) (L m) f) = aeval (values g) f :=
  IsLocalization.Away.lift_eq (den m) (den_unit g) f

theorem specialize_group (g : GroupT m R) :
    groupMap (specialize g) (universal m) = g := by
  have H (i : Option (Fin m)) :
      specialize g (algebraMap (Parameters m) (L m) (X i)) = values g i := by
    rw [specialize_base,aeval_X]
  exact Prod.ext (Units.ext (H none)) (funext fun i => Units.ext (H (some i)))

theorem generic_base (f : Parameters m) :
    specialize (generic m) (algebraMap (Parameters m) (L m) f) =
      algebraMap (Parameters m) (K m) f := by
  rw [specialize_base]
  have h : aeval (values (generic m)) = IsScalarTower.toAlgHom ℂ (Parameters m) (K m) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    cases i <;> rfl
  rw [h]
  rfl

theorem vanishing (x : L m) :
    (∀ g : GroupT m ℂ, specialize g x = 0) ↔ specialize (generic m) x = 0 := by
  obtain ⟨l,F,hF⟩ := IsLocalization.Away.surj (den m) x
  have hgen := congrArg (specialize (generic m)) hF
  rw [map_mul,map_pow,generic_base,generic_base] at hgen
  have hd := (map_ne_zero_iff _ (IsFractionRing.injective (Parameters m) (K m))).mpr (den_ne m)
  have he (g : GroupT m ℂ) := congrArg (specialize g) hF
  constructor
  · intro h
    have hz : F * den m = 0 := by
      apply MvPolynomial.funext
      intro v
      change aeval v (F * den m) = aeval (R := ℂ) v (0 : Parameters m)
      rw [map_mul,map_zero]
      by_cases hv : aeval (R := ℂ) v (den m) = 0
      · rw [hv,mul_zero]
      rw [den,map_prod] at hv
      have hx := Finset.prod_ne_zero_iff.mp hv
      let u (i : Option (Fin m)) := Units.mk0 _ (show v i ≠ 0 by
        simpa only [aeval_X] using hx i (Finset.mem_univ _))
      let g : GroupT m ℂ := (u none,fun i => u (some i))
      have hh := he g
      have hv' : values g = v := by funext i; cases i <;> rfl
      rw [map_mul,h,zero_mul,specialize_base,hv'] at hh
      rw [← hh,zero_mul]
    have hF' := (mul_eq_zero.mp hz).resolve_right (den_ne m)
    rw [hF',map_zero] at hgen
    exact (mul_eq_zero.mp hgen).resolve_right (pow_ne_zero _ hd)
  · intro h g
    rw [h,zero_mul] at hgen
    have hz := (map_eq_zero_iff _ (IsFractionRing.injective (Parameters m) (K m))).mp hgen.symm
    have hh := he g
    rw [map_mul,map_pow,hz,map_zero,map_zero] at hh
    exact ((IsLocalization.Away.algebraMap_isUnit (S := L m) (den m)).map
      (specialize g) |>.pow l).mul_left_eq_zero.mp hh

end KorasRussell.Actions.Laurent
