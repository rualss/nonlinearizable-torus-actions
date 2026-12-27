module

public import KorasRussell.Cylinders.Linear.FibreData

/-!
# Clearing the free variable in a linear fibre

For x = aw+b and a nonzero, the coefficient algebra injects into every
fibre. A power of a returns every element of the fibre to that algebra.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]

/-- An affine expression in the free variable. -/
def linear (a b : T) : T[X] := C a * X + C b

/-- Restrict a fibre homomorphism to the coefficient algebra. -/
def coeffMap (ρ : T[X] →ₐ[k] N) : T →ₐ[k] N := ρ.comp CAlgHom

theorem coeffMap_apply (ρ : T[X] →ₐ[k] N) (t : T) : coeffMap ρ t = ρ (C t) := rfl

theorem subtract (a b : T) (α : k) :
    linear a b - algebraMap k T[X] α = linear a (b - algebraMap k T α) := by
  rw [linear, linear, Polynomial.algebraMap_apply, map_sub, add_sub_assoc]

variable {ρ : T[X] →ₐ[k] N} {a b : T}

theorem linear_relation (h : ∀ H, ρ H = 0 ↔ linear a b ∣ H) :
    coeffMap ρ a * ρ X = coeffMap ρ (-b) := by
  have he := (h _).mpr (dvd_refl _)
  rw [linear, map_add, map_mul, add_eq_zero_iff_eq_neg] at he
  rw [map_neg]
  exact he

theorem coeffMap_injective [IsDomain T] (ha : a ≠ 0)
    (h : ∀ H, ρ H = 0 ↔ linear a b ∣ H) : Function.Injective (coeffMap ρ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  change ρ (C t) = 0 at ht
  by_contra hn
  have he := natDegree_le_of_dvd ((h _).mp ht) (C_ne_zero.mpr hn)
  rw [linear, natDegree_linear ha, natDegree_C] at he
  exact Nat.not_succ_le_zero _ he

theorem clear (h : ∀ H, ρ H = 0 ↔ linear a b ∣ H) (g : T[X]) :
    ∃ (m : ℕ) (u : T), coeffMap ρ a ^ m * ρ g = coeffMap ρ u := by
  induction g using Polynomial.induction_on with
  | C c => exact ⟨0,c,by rw [pow_zero, one_mul, coeffMap_apply]⟩
  | add g g' hg hg' =>
    obtain ⟨n, u, hu⟩ := hg
    obtain ⟨m, v, hv⟩ := hg'
    refine ⟨n+m, a^m*u + a^n*v, ?_⟩
    rw [map_add, pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hu, ← hv]
    ring
  | monomial n c ih =>
    obtain ⟨m,u,hu⟩ := ih
    refine ⟨m+1, u * (-b), ?_⟩
    rw [pow_succ, pow_succ, ← mul_assoc (C c), map_mul ρ, mul_mul_mul_comm,
      hu, linear_relation h, map_mul]

theorem descend_product (h : ∀ H, ρ H = 0 ↔ linear a b ∣ H) {u v : T}
    (hdiv : ∃ G : T[X], coeffMap ρ u = coeffMap ρ v * ρ G) :
    ∃ l r : T, u = v*l + b*r := by
  obtain ⟨G, hG⟩ := hdiv
  have hz : ρ (C u - C v * G) = 0 := by
    rw [map_sub, map_mul, sub_eq_zero]
    exact hG
  obtain ⟨H, hH⟩ := (h _).mp hz
  have hv := congrArg (eval 0) hH
  rw [linear, eval_sub, eval_C, eval_mul, eval_C, eval_mul, eval_add, eval_mul,
    eval_C, eval_X, mul_zero, zero_add, eval_C] at hv
  exact ⟨eval 0 G, eval 0 H, by rw [sub_eq_iff_eq_add'.mp hv]⟩

end KorasRussell.Cylinders.Linear
