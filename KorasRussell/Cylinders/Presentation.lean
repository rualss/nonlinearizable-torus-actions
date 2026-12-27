module

public import KorasRussell.Basic.Regular
public import KorasRussell.Cylinders.Transition
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Presenting a cylinder by an auxiliary triple

In the cylinder over the equation of exponent d, put
`P = (y + x^n s, z, t)`. The defining equation evaluated at P equals
`x^(d+n) s`. Conversely, divisibility by that power constructs an algebra
homomorphism with prescribed values for x and P. The homomorphism is unique
as soon as the target value of x is regular.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders

variable (k : Type*) [CommRing k] (p q d n : ℕ)

/-- Adjoin a single free variable to the hypersurface ring. -/
abbrev Cylinder := Polynomial (KR k p q d)

/-- The marked base coordinate on the cylinder. -/
def axis : Cylinder k p q d := C (KR.x k p q d)

/-- The auxiliary triple with the free variable inserted in the first entry. -/
def triple : Point (Cylinder k p q d) :=
  ⟨C (KR.y k p q d) + axis k p q d ^ n * X, C (KR.z k p q d), C (KR.t k p q d)⟩

theorem axis_regular [IsDomain k] (hq : 0 < q) :
    IsLeftRegular (axis k p q d) := by
  intro f g h
  change C (KR.x k p q d) * f = C (KR.x k p q d) * g at h
  ext i
  apply (KR.x_regular_of_pos k p q d hq).left
  simpa only [Polynomial.coeff_C_mul] using congrArg (fun r : Cylinder k p q d => r.coeff i) h

theorem relation_triple :
    relation p q d (axis k p q d) (triple k p q d n) = axis k p q d ^ (d+n) * X := by
  have h := congrArg C (KR.rel k p q d)
  simp only [map_add, map_mul, map_pow, map_zero] at h
  simp only [relation, cusp, triple, axis, pow_add]
  linear_combination h

theorem dvd_triple : axis k p q d ^ (d+n) ∣
    relation p q d (axis k p q d) (triple k p q d n) :=
  ⟨X, relation_triple k p q d n⟩

variable {R : Type*} [CommRing R] [Algebra k R]

/-- Recover the free variable as a quotient and adjust the first coordinate. -/
theorem lift_triple (x : R) (P : Point R) (h : x^(d+n) ∣ relation p q d x P) :
    ∃ φ : Cylinder k p q d →ₐ[k] R,
      φ (axis k p q d) = x ∧ (triple k p q d n).map φ.toRingHom = P := by
  obtain ⟨s, hs⟩ := h
  have he : x + x^d * (P.y - x^n*s) + P.z^p + P.t^q = 0 := by
    rw [relation, cusp, pow_add] at hs
    linear_combination hs
  let f := KR.lift k p q d x (P.y - x^n*s) P.z P.t he
  refine ⟨aevalTower f s, ?_, ?_⟩
  · rw [axis, aevalTower_C]
    exact KR.lift_x _ _ _ _ _ _ _ _ _
  · simp [Point.map, triple, axis, f]

variable {k p q d n}

/-- Equality on x and the auxiliary triple determines a map into a ring
where the common image of x is regular. -/
theorem hom_ext {φ ψ : Cylinder k p q d →ₐ[k] R}
    (hx : φ (axis k p q d) = ψ (axis k p q d))
    (hr : IsLeftRegular (ψ (axis k p q d)))
    (hP : (triple k p q d n).map φ.toRingHom = (triple k p q d n).map ψ.toRingHom) :
    φ = ψ := by
  have hz : φ (C (KR.z k p q d)) = ψ (C (KR.z k p q d)) := congrArg Point.z hP
  have ht : φ (C (KR.t k p q d)) = ψ (C (KR.t k p q d)) := congrArg Point.t hP
  have hy : φ (C (KR.y k p q d)) = ψ (C (KR.y k p q d)) := by
    have h₀ (f : Cylinder k p q d →ₐ[k] R) : f (axis k p q d) +
        f (axis k p q d) ^ d * f (C (KR.y k p q d)) +
        f (C (KR.z k p q d)) ^ p + f (C (KR.t k p q d)) ^ q = 0 := by
      simpa only [axis, map_add, map_pow, map_mul, map_zero]
        using congrArg f (congrArg C (KR.rel k p q d))
    have hφ := h₀ φ
    rw [hx, hz, ht] at hφ
    apply hr.pow d
    linear_combination hφ - h₀ ψ
  apply Polynomial.algHom_ext'
  · apply KR.hom_ext
    · exact hx
    · exact hy
    · exact hz
    · exact ht
  · have hs : φ (C (KR.y k p q d) + axis k p q d ^ n * X) =
        ψ (C (KR.y k p q d) + axis k p q d ^ n * X) := congrArg Point.y hP
    simp only [map_add, map_mul, map_pow, hx, hy] at hs
    exact (hr.pow n) (add_left_cancel hs)

end KorasRussell.Cylinders
