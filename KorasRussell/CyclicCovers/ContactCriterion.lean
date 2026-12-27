module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Contact in a monogenic algebra

A divisor `X-H` of `F G` splits into a divisor of `F` and a divisor of `G`
in any decomposition monoid. Evaluating polynomial representatives and
their first derivatives at `H` gives a criterion in the coefficient ring.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {R : Type*} [CommRing R]

theorem eval_dvd_eval_of_divisible (p b : R[X]) (H : R)
    (h : AdjoinRoot.mk p (X - C H) ∣ AdjoinRoot.mk p b) :
    eval H p ∣ eval H b := by
  obtain ⟨v, hv⟩ := h
  obtain ⟨w, rfl⟩ := AdjoinRoot.mk_surjective v
  rw [← map_mul, AdjoinRoot.mk_eq_mk] at hv
  have := map_dvd (evalRingHom H) hv
  simpa only [coe_evalRingHom, eval_sub, eval_mul, eval_X, eval_C,
    sub_self, zero_mul, sub_zero] using this

theorem linear_dvd_value (p : R[X]) (H : R) :
    AdjoinRoot.mk p (X - C H) ∣ AdjoinRoot.of p (eval H p) := by
  have hd := map_dvd (AdjoinRoot.mk p) (X_sub_C_dvd_sub_C_eval (p := p) (a := H))
  rw [map_sub (AdjoinRoot.mk p) p, AdjoinRoot.mk_self, zero_sub, dvd_neg] at hd
  exact hd

variable [IsDomain R]

theorem eval_ne_zero_of_domain (p : R[X]) [IsDomain (AdjoinRoot p)]
    (hp : 2 ≤ p.natDegree) (H : R) : eval H p ≠ 0 := by
  have hn : p ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hp
    omega
  have hprime := (Ideal.span_singleton_prime hn).mp
    ((Ideal.Quotient.isDomain_iff_prime (Ideal.span {p})).mp
      (show IsDomain (AdjoinRoot p) from inferInstance))
  intro he
  have hd := (irreducible_X_sub_C H).dvd_symm hprime.irreducible
    (dvd_iff_isRoot.mpr (IsRoot.def.mpr he))
  have := natDegree_le_of_dvd hd (X_sub_C_ne_zero H)
  rw [natDegree_X_sub_C] at this
  omega

/-- If `p(H) = F G` is a nonzero product of elements in a proper ideal,
the derivative cannot belong to that ideal in a factorial cover. -/
theorem derivative_notMem_of_factorization
    (p : R[X]) [DecompositionMonoid (AdjoinRoot p)] (H F G : R)
    (he : eval H p = F * G) (hne : eval H p ≠ 0)
    (I : Ideal R) (hI : I ≠ ⊤) (hF : F ∈ I) (hG : G ∈ I) :
    eval H (derivative p) ∉ I := by
  intro hd
  have hv := linear_dvd_value p H
  rw [he, map_mul] at hv
  obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hv
  obtain ⟨u, rfl⟩ := AdjoinRoot.mk_surjective a
  obtain ⟨v, rfl⟩ := AdjoinRoot.mk_surjective b
  rw [he] at hne
  have hu : eval H u ∈ I := by
    have h := eval_dvd_eval_of_divisible p (u * C G) H (by
      rw [hab, map_mul]
      exact mul_dvd_mul_left _ hb)
    rw [he, eval_mul, eval_C, mul_dvd_mul_iff_right (right_ne_zero_of_mul hne)] at h
    exact I.mem_of_dvd h hF
  have hv' : eval H v ∈ I := by
    have h := eval_dvd_eval_of_divisible p (C F * v) H (by
      rw [hab, map_mul]
      exact mul_dvd_mul_right ha _)
    rw [he, eval_mul, eval_C, mul_dvd_mul_iff_left (left_ne_zero_of_mul hne)] at h
    exact I.mem_of_dvd h hG
  rw [← map_mul, AdjoinRoot.mk_eq_mk] at hab
  obtain ⟨w, hw⟩ := hab
  have hlin := congrArg (fun f : R[X] ↦ eval H (derivative f)) hw
  simp only [map_sub, derivative_X, derivative_C, sub_zero, derivative_mul,
    eval_sub, eval_one, eval_add, eval_mul, he] at hlin
  apply hI
  rw [Ideal.eq_top_iff_one, sub_eq_iff_eq_add.mp hlin]
  exact I.add_mem (I.add_mem (I.mul_mem_right _ hd) (I.mul_mem_right _ (I.mul_mem_right _ hF)))
    (I.add_mem (I.mul_mem_left _ hv') (I.mul_mem_right _ hu))

end KorasRussell.PolynomialCover
