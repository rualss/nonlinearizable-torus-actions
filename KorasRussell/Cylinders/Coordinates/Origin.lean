module

public import KorasRussell.Cylinders.Coordinates.Fibres

/-!
# Scalar residues are impossible for polynomial coordinates

The marked function has zero differential at the origin. Every element
congruent to a scalar modulo this function also has zero differential
there, which excludes a free coordinate.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Coordinates

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
variable {p q d : ℕ}

private theorem tangent_zero (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    {x y z t : T[X]} (he : x + x^d*y + z^p + t^q = 0)
    (ε : T[X] →ₐ[k] k) (hx : ε x = 0) (hz : ε z = 0) (ht : ε t = 0) :
    ε (derivative x) = 0 := by
  have hh := congrArg (fun F : T[X] => ε (derivative F)) he
  simpa only [derivative_add, derivative_mul, derivative_pow, map_add, map_mul, map_pow,
    hx,hz,ht,zero_pow (show d-1 ≠ 0 by omega),zero_pow (show d ≠ 0 by omega),
    zero_pow (show p-1 ≠ 0 by omega),zero_pow (show q-1 ≠ 0 by omega),
    zero_mul,mul_zero,add_zero,map_zero] using hh

theorem nonscalar (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) {f : KR k p q d}
    (h : φ (C f) = X) (c : k) : ¬ KR.x k p q d ∣ f - algebraMap k _ c := by
  let o := KR.lift k p q d (0 : k) 0 0 0
    (by simp [zero_pow (show p ≠ 0 by omega),zero_pow (show q ≠ 0 by omega)])
  let ε := (aevalTower o (0 : k)).comp φ.symm.toAlgHom
  let ψ := φ.toAlgHom.comp (CAlgHom (R := k) (A := KR k p q d))
  have ho (a : KR k p q d) : ε (ψ a) = o a := by
    change aevalTower o 0 (φ.symm (φ (C a))) = o a
    rw [φ.symm_apply_apply,aevalTower_C]
  have hx : ε (ψ (KR.x k p q d)) = 0 := (ho _).trans (KR.lift_x _ _ _ _ _ _ _ _ _)
  have hz : ε (ψ (KR.z k p q d)) = 0 := (ho _).trans (KR.lift_z _ _ _ _ _ _ _ _ _)
  have ht : ε (ψ (KR.t k p q d)) = 0 := (ho _).trans (KR.lift_t _ _ _ _ _ _ _ _ _)
  have he := congrArg ψ (KR.rel k p q d)
  simp only [map_add,map_mul,map_pow,map_zero] at he
  have hu := tangent_zero hp hq hd he ε hx hz ht
  rintro ⟨v,hv⟩
  have hh := congrArg (fun a => ε (derivative (ψ a))) hv
  rw [map_sub, show ψ f = X from h, ψ.commutes, Polynomial.algebraMap_apply, derivative_sub,
    derivative_X,derivative_C, sub_zero, map_one, map_mul, derivative_mul, map_add, map_mul,
    map_mul, hx, hu, zero_mul, zero_mul, add_zero] at hh
  exact one_ne_zero hh

end KorasRussell.Cylinders.Coordinates
