module

public import KorasRussell.Cylinders.Separated.FirstLine
public import KorasRussell.Cylinders.Separated.Vertical

/-!
# The scalar value on the singular plane

For a nonvertical projection the contraction of the plane ideal is
principal, and cannot contain the nonzero slope. In the case of scalar
coefficients this forces a constant value of the free variable on
the plane. Restriction to this value preserves the conormal square.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.PolynomialCover
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]

omit [Algebra k T] in
theorem eval_mem {J : Ideal T[X]} {c : T} (h : X - C c ∈ J) {F : T[X]} (hF : F ∈ J) :
    F.eval c ∈ J.comap C := by
  have hd : X - C c ∣ F - C (F.eval c) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  have hu := J.sub_mem hF (J.mem_of_dvd hd h)
  rw [sub_sub_cancel] at hu
  exact hu

omit [Algebra k T] in
theorem eval_square {J : Ideal T[X]} {c : T} (h : X - C c ∈ J)
    {F : T[X]} (hF : F ∈ J^2) : F.eval c ∈ (J.comap C)^2 := by
  rw [pow_two] at hF ⊢
  refine Submodule.mul_induction_on hF ?_ ?_
  · intro a ha b hb
    rw [eval_mul]
    exact Ideal.mul_mem_mul (eval_mem h ha) (eval_mem h hb)
  · intro a b ha hb
    rw [eval_add]
    exact Submodule.add_mem _ ha hb

theorem scalar_map (P : k[X]) : P.map (algebraMap k T) = aeval (X : T[X]) P := by
  rw [← aeval_map_algebraMap T X P, aeval_X_left_apply]

namespace Presentation

variable [CharZero k] [IsAlgClosed k]
variable {p q d : ℕ} (M : Presentation k T p q d)
variable {a b : T} {P : T[X]} {Q : k[X]}

omit [CharZero k] in
theorem critical (hp : 0 < P.natDegree) (ha : a ≠ 0) (hx : M.x = form a b P)
    (h : (M.locus.comap C).map C ≠ M.locus) :
    (M.locus.comap C).IsPrincipal ∧ derivative P ∈ M.locus := by
  obtain ⟨hDom,hFac,hNoeth,_⟩ := M.coefficients
  have := M.locus_prime
  have hpr := projection_principal M.locus M.height h
  have hna : C a ∉ M.locus := by
    intro hy
    have hz : C b ∈ M.locus := by
      have hh := M.locus.sub_mem M.x_mem (M.locus.mul_mem_right P hy)
      rw [hx, form, add_sub_cancel_left] at hh
      exact hh
    have hdeg : 0 < M.x.natDegree := by rw [hx, degree_form ha]; exact hp
    apply not_mem_principal_extension (M.locus.comap C) hpr M.x_prime hdeg
    rw [hx, form]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C hy))
      (Ideal.mem_map_of_mem C hz)
  have he := M.derivative_mem (translation k T)
  change derivative M.x ∈ M.locus at he
  rw [hx, form, derivative_add, derivative_C_mul, derivative_C, add_zero] at he
  exact ⟨hpr, (M.locus_prime.mem_or_mem he).resolve_left hna⟩

theorem scalar_value (hq : 0 < Q.natDegree)
    (h : derivative (Q.map (algebraMap k T)) ∈ M.locus) :
    ∃ c : k, X - C (algebraMap k T c) ∈ M.locus := by
  rw [derivative_map, scalar_map] at h
  have hu : IsAlgebraic k (M.planeMap X) := by
    refine ⟨derivative Q, derivative_ne_zero.mpr hq.ne', ?_⟩
    rw [aeval_algHom_apply, M.plane_zero]
    exact h
  obtain ⟨c,hc⟩ := scalar_of_algebraic hu
  exact ⟨c, by rw [← M.plane_zero, map_sub, ← Polynomial.algebraMap_apply,
    M.planeMap.commutes, hc, sub_self]⟩

end Presentation
end KorasRussell.Cylinders.Separated
