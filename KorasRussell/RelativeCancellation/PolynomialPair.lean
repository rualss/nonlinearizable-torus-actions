module

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import KorasRussell.RelativeCancellation.Model

/-!
# Polynomial quotient and recovery for the common pair

The inverse calculation uses the units F(u) and v only. In particular there
is no need to remove the divisor x = 0 from this chart.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Model

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable (m : ℕ) (F : Polynomial k) (G : Plane k)

theorem identity (x y z a : R) :
    x * secondAt m F G x y z a =
      middle F G x y a ^ m + first m x y z * Polynomial.aeval a F ^ m := by
  let f := Polynomial.aeval a F
  let g := aeval ![x,a] G
  let t := middle F G x y a
  have he : difference m t (f*y) * (x*g) = t^m - f^m * y^m := by
    have hh := geom_sum₂_mul t (f*y) m
    rw [show t - f*y = x*g from add_sub_cancel_right _ _, mul_pow] at hh
    exact hh
  change x * (f^m*z + g * difference m t (f*y)) = t^m + (x*z-y^m) * f^m
  linear_combination he

theorem polynomialPair :
    (X 0 : Three k) * v m F G =
      s m F G ^ m + u k m * Polynomial.aeval (u k m) F ^ m :=
  identity m F G _ _ _ _

theorem solve (a b t : R) (h : IsUnit (Polynomial.aeval a F * b)) :
    ∃ x y z : R, first m x y z = a ∧ middle F G x y a = t ∧ secondAt m F G x y z a = b := by
  let f := Polynomial.aeval a F
  obtain ⟨hf, hb⟩ := IsUnit.mul_iff.mp h
  obtain ⟨x, hx⟩ := (hb.dvd : b ∣ t^m + a*f^m)
  obtain ⟨y, hy⟩ := (hf.dvd : f ∣ t - x * aeval ![x,a] G)
  have ht : middle F G x y a = t := by
    change x * aeval ![x,a] G + f * y = t
    rw [← hy, add_sub_cancel]
  let r := aeval ![x,a] G * difference m (middle F G x y a) (f*y)
  obtain ⟨z, hz⟩ := ((hf.pow m).dvd : f^m ∣ b - r)
  have hv : secondAt m F G x y z a = b := by
    change f^m*z + r = b
    rw [← hz, sub_add_cancel]
  refine ⟨x,y,z,?_,ht,hv⟩
  apply (hf.pow m).mul_right_cancel
  have he := identity m F G x y z a
  rw [ht, hv, mul_comm x b, ← hx] at he
  exact (add_left_cancel he).symm

theorem unique {x y z x' y' z' a b t : R} (h : IsUnit (Polynomial.aeval a F * b))
    (hu : first m x y z = a) (hu' : first m x' y' z' = a)
    (ht : middle F G x y a = t) (ht' : middle F G x' y' a = t)
    (hv : secondAt m F G x y z a = b) (hv' : secondAt m F G x' y' z' a = b) :
    x = x' ∧ y = y' ∧ z = z' := by
  obtain ⟨hf, hb⟩ := IsUnit.mul_iff.mp h
  have hx : x = x' := by
    apply hb.mul_right_cancel
    rw [← hv, identity, ht, hu, hv, ← hv', identity, ht', hu']
  subst x'
  have hy : y = y' := by
    apply hf.mul_left_cancel
    exact add_left_cancel (ht.trans ht'.symm)
  subst y'
  have hz : z = z' := by
    apply (hf.pow m).mul_left_cancel
    exact add_right_cancel (hv.trans hv'.symm)
  exact ⟨rfl,rfl,hz⟩

theorem map_middle {T : Type*} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T)
    (x y a : R) :
    φ (middle F G x y a) = middle F G (φ x) (φ y) (φ a) := by
  have h : (fun i : Fin 2 => φ (![x,a] i)) = ![φ x, φ a] := by funext i; fin_cases i <;> rfl
  rw [middle, middle, map_add, map_mul, MvPolynomial.comp_aeval_apply, h, map_mul,
      Polynomial.aeval_algHom_apply]

theorem map_secondAt {T : Type*} [CommRing T] [Algebra k T] (φ : R →ₐ[k] T)
    (x y z a : R) :
    φ (secondAt m F G x y z a) = secondAt m F G (φ x) (φ y) (φ z) (φ a) := by
  have h : (fun i : Fin 2 => φ (![x,a] i)) = ![φ x, φ a] := by funext i; fin_cases i <;> rfl
  simp only [secondAt, difference, map_add, map_mul, map_pow, map_middle, map_sum,
    MvPolynomial.comp_aeval_apply, h, Polynomial.aeval_algHom_apply]

theorem map_u (φ : Three k →ₐ[k] R) : φ (u k m) = first m (φ (X 0)) (φ (X 1)) (φ (X 2)) := by
  rw [u, first, map_sub, map_mul, map_pow]
  rfl

theorem map_s (φ : Three k →ₐ[k] R) :
    φ (s m F G) = middle F G (φ (X 0)) (φ (X 1)) (φ (u k m)) :=
  map_middle _ _ _ _ _ _

theorem map_v (φ : Three k →ₐ[k] R) :
    φ (v m F G) = secondAt m F G (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (u k m)) :=
  map_secondAt _ _ _ _ _ _ _ _

theorem map_speed (φ : Three k →ₐ[k] R) :
    φ (speed m F G) = Polynomial.aeval (φ (u k m)) F * φ (v m F G) := by
  rw [speed, map_mul, Polynomial.aeval_algHom_apply]

theorem map_denominator (φ : Plane k →ₐ[k] R) :
    φ (denominator F) = Polynomial.aeval (φ (X 0)) F * φ (X 1) := by
  rw [denominator, map_mul, Polynomial.aeval_algHom_apply]

theorem lift_triple (a b t : R) (h : IsUnit (Polynomial.aeval a F * b)) :
    ∃ φ : Three k →ₐ[k] R, φ (u k m) = a ∧ φ (v m F G) = b ∧ φ (s m F G) = t := by
  obtain ⟨x,y,z,hu,ht,hv⟩ := solve m F G a b t h
  let φ : Three k →ₐ[k] R := aeval ![x,y,z]
  have hx : φ (X 0) = x := aeval_X _ _
  have hy : φ (X 1) = y := aeval_X _ _
  have hz : φ (X 2) = z := aeval_X _ _
  have ha : φ (u k m) = a := by rw [map_u, hx, hy, hz, hu]
  exact ⟨φ,ha,by rw [map_v, hx,hy,hz,ha,hv], by rw [map_s,hx,hy,ha,ht]⟩

theorem triple_ext (φ ψ : Three k →ₐ[k] R) (h : IsUnit (ψ (speed m F G)))
    (ha : φ (u k m) = ψ (u k m)) (hb : φ (v m F G) = ψ (v m F G))
    (ht : φ (s m F G) = ψ (s m F G)) : φ = ψ := by
  rw [map_speed] at h
  have he := unique m F G h ((map_u m φ).symm.trans ha) (map_u m ψ).symm
    (by rw [← ha, ← map_s, ht]) (map_s m F G ψ).symm
    (by rw [← ha, ← map_v, hb]) (map_v m F G ψ).symm
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2

end KorasRussell.Relative.Model
