module

public import Mathlib.Tactic.LinearCombination
public import KorasRussell.RelativeCancellation.MinimalElement

/-!
# Differentiating with respect to the least element

On the subalgebra, all gradients are scalar multiples of the gradient of
the least element. The multiplication factors lie in the subalgebra and
strictly lower total degree on nonconstant elements.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

variable {R : Type*} [CommRing R] {σ : Type*} {A : Subalgebra R (MvPolynomial σ R)}
  {x y : MvPolynomial σ R}

theorem substitute_mem (hx : x ∈ A) (hy : y ∈ A) (p : MvPolynomial (Fin 2) R) :
    aeval ![x,y] p ∈ A := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact A.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    exact A.mul_mem hp ((Fin.forall_fin_two (p := fun j => ![x,y] j ∈ A)).mpr ⟨hx,hy⟩ i)

variable [Algebra ℚ R] [IsDomain R]

theorem gradient_relation (hA : Algebra.trdeg R A = 1) (hx : x ∈ A) (hy : y ∈ A)
    (hpx : 0 < x.totalDegree) (hpy : 0 < y.totalDegree) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ 0 ∧ q ≠ 0 ∧
      ∀ i, p * pderiv i x = q * pderiv i y := by
  classical
  let ψ := aeval (R := R) ![x,y]
  have hn : ¬Function.Injective ψ := no_pair hA hx hy
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨f, hf, hf'⟩ := hn
  let P (n : ℕ) := ∃ g, ψ g = 0 ∧ g ≠ 0 ∧ g.totalDegree = n
  have he : ∃ n, P n := ⟨_, f, hf, hf', rfl⟩
  obtain ⟨g, hg, hg', hd⟩ := Nat.find_spec he
  have small (i : Fin 2) (h : ψ (pderiv i g) = 0) : pderiv i g = 0 := by
    by_contra h'
    have hlt := (derivative_smaller h').trans_eq hd
    exact Nat.find_min he hlt ⟨_, h, h', rfl⟩
  have pair : ¬(ψ (pderiv 0 g) = 0 ∧ ψ (pderiv 1 g) = 0) := by
    rintro ⟨h0, h1⟩
    have hc := constant_of_partials (p := g)
      (Fin.forall_fin_two.mpr ⟨small _ h0, small _ h1⟩)
    have hs : C (σ := σ) (g.coeff 0) = 0 := by rw [hc, show ψ = _ from rfl, aeval_C] at hg; exact hg
    have hzero := (map_eq_zero_iff _ (C_injective σ R)).mp hs
    exact hg' (by rw [hc, hzero, map_zero])
  have rel (i : σ) : -ψ (pderiv 0 g) * pderiv i x = ψ (pderiv 1 g) * pderiv i y := by
    have hh := congrArg (pderiv i) hg
    change pderiv i (aeval ![x,y] g) = _ at hh
    rw [map_zero, chain] at hh
    unfold ψ
    linear_combination -hh
  refine ⟨_, A.neg_mem (substitute_mem hx hy _), _, substitute_mem hx hy _, ?_, ?_, rel⟩
  · intro h
    obtain ⟨i, hi⟩ := has_partial hpy
    have hh := rel i
    rw [h, zero_mul] at hh
    exact pair ⟨neg_eq_zero.mp h, (mul_eq_zero.mp hh.symm).resolve_right hi⟩
  · intro h
    obtain ⟨i, hi⟩ := has_partial hpx
    have hh := rel i
    rw [h, zero_mul] at hh
    exact pair ⟨neg_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hi), h⟩

theorem LeastElement.gradientUnit (hx : LeastElement A x) {q : MvPolynomial σ R}
    (hq : q ∈ A) (h : ∀ i, q ∣ pderiv i x) : IsUnit q := by
  obtain ⟨i, hi⟩ := has_partial hx.pos
  have hh : q.totalDegree < x.totalDegree := by
    obtain ⟨b, hb⟩ := h i
    have hne := mul_ne_zero_iff.mp (show q*b ≠ 0 by rwa [← hb])
    have hlt := derivative_smaller hi
    rw [hb, totalDegree_mul_of_isDomain hne.1 hne.2] at hlt
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hlt
  have h0 := Nat.eq_zero_of_not_pos (fun h => hh.not_ge (hx.minimal _ hq h))
  have hc := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hc] at h ⊢
  exact hx.primitive _ (scalar_dvd hx.normalized h)

theorem LeastElement.differentiate [UniqueFactorizationMonoid R] (hx : LeastElement A x)
    (hA : Algebra.trdeg R A = 1) (hclosed : FactorClosed A) (hy : y ∈ A)
    (hpy : 0 < y.totalDegree) :
    ∃ z ∈ A, z.totalDegree < y.totalDegree ∧
      ∀ i, pderiv i y = z * pderiv i x := by
  obtain ⟨p,hp,q,hq,hp',hq',h⟩ := gradient_relation hA hx.mem hy hx.pos hpy
  obtain ⟨p', q', d, cop, h₁, h₂⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors p hp' q
  have hqp : d * q' ≠ 0 := by rwa [h₂]
  have hd : d ≠ 0 := left_ne_zero_of_mul hqp
  have hq'₀ : q' ≠ 0 := right_ne_zero_of_mul hqp
  have hq'A := (hclosed d q' hqp (by rwa [h₂])).2
  have hr (i : σ) : p' * pderiv i x = q' * pderiv i y := by
    apply mul_left_cancel₀ hd
    rw [← mul_assoc, ← mul_assoc, h₁, h₂, h]
  have hu := hx.gradientUnit hq'A
    (fun i => cop.symm.dvd_of_dvd_mul_left ⟨_, hr i⟩)
  obtain ⟨z, hz⟩ := (hu.dvd : q' ∣ p')
  have hpq : d * q' * z = p := by rw [mul_assoc, ← hz, h₁]
  have hzA := (hclosed _ _ (by rwa [hpq]) (by rwa [hpq])).2
  have hrel (i : σ) : pderiv i y = z * pderiv i x := by
    apply mul_left_cancel₀ hq'₀
    rw [← hr, hz, mul_assoc]
  obtain ⟨i, hi⟩ := has_partial hpy
  have hlt := derivative_smaller hi
  rw [hrel] at hi hlt
  obtain ⟨hz', hi'⟩ := mul_ne_zero_iff.mp hi
  rw [totalDegree_mul_of_isDomain hz' hi'] at hlt
  exact ⟨_, hzA, lt_of_le_of_lt (Nat.le_add_right _ _) hlt, hrel⟩

end KorasRussell.Relative
