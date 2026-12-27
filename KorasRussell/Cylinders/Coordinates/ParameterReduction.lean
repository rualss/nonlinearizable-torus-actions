module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# Reduction and the simple root condition on a two-generator algebra

On a scalar level of an element of k[x,u], a simple root in u at x=0
makes u minus its value divisible by x after multiplying by an element
nonvanishing there. The same multiplier works for every polynomial in x,u.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Coordinates

variable {k A R : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing R] [Algebra k R]
variable {x u f : A}

theorem parameter_reduction (h : f ∈ Algebra.adjoin k {x,u}) :
    ∃ (P : k[X]) (v : A), v ∈ Algebra.adjoin k {x,u} ∧ f = aeval u P + x*v := by
  let S := Algebra.adjoin k {x,u}
  have hx : x ∈ S := Algebra.subset_adjoin (by simp)
  induction h using Algebra.adjoin_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ⟨0,1,S.one_mem,by rw [map_zero, zero_add, mul_one]⟩
    · exact ⟨X,0,S.zero_mem,by rw [aeval_X, mul_zero, add_zero]⟩
  | algebraMap c => exact ⟨C c, 0, S.zero_mem,by rw [aeval_C, mul_zero, add_zero]⟩
  | add y z _ _ hy hz =>
    obtain ⟨P,v,hv,rfl⟩ := hy
    obtain ⟨Q,w,hw,rfl⟩ := hz
    exact ⟨P+Q,v+w,S.add_mem hv hw,by rw [map_add]; ring⟩
  | mul y z hy hz h h' =>
    obtain ⟨P,v,hv,he⟩ := h
    obtain ⟨Q,w,hw,he'⟩ := h'
    refine ⟨P*Q,v*z+(y-x*v)*w,S.add_mem (S.mul_mem hv hz)
      (S.mul_mem (S.sub_mem hy (S.mul_mem hx hv)) hw), ?_⟩
    rw [map_mul, he, he']
    ring

theorem adjoin_image (π : A →ₐ[k] R) (h : f ∈ Algebra.adjoin k {x,u}) :
    π f ∈ Algebra.adjoin k {π x,π u} := by
  rw [← Set.image_pair, ← π.map_adjoin]
  exact ⟨f,h,rfl⟩

theorem parameter_mem (S : Subalgebra k A) (hu : u ∈ S) (P : k[X]) : aeval u P ∈ S := by
  induction P using Polynomial.induction_on with
  | C c => rw [aeval_C]; exact S.algebraMap_mem _
  | add f g hf hg => rw [map_add]; exact S.add_mem hf hg
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact S.mul_mem ih hu

variable {v : A} {P : k[X]} {c r : k}

theorem simple_root (h : P.eval r = c) (hd : (derivative P).eval r ≠ 0)
    (he : aeval u P + x*v = algebraMap k A c)
    (hv : v ∈ Algebra.adjoin k {x,u}) (ε : A →ₐ[k] k) (hu : ε u = r) :
    ∃ b ∈ Algebra.adjoin k {x,u}, ε b ≠ 0 ∧
      ∃ a ∈ Algebra.adjoin k {x,u}, b*(u-algebraMap k A r) = x*a := by
  obtain ⟨Q,hQ⟩ := ((dvd_iff_isRoot (p := P-C c) (a := r)).mpr
    (by rw [IsRoot.def, eval_sub, h, eval_C, sub_self]))
  have hq : Q.eval r ≠ 0 := by
    have hh := congrArg (fun G : k[X] => (derivative G).eval r) hQ
    simp only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hh
    exact hh ▸ hd
  refine ⟨aeval u Q, parameter_mem _ (Algebra.subset_adjoin (by simp)) _, ?_, -v,
    Subalgebra.neg_mem _ hv, ?_⟩
  · rw [← aeval_algHom_apply, hu, coe_aeval_eq_eval]
    exact hq
  · have hh := congrArg (aeval u) hQ
    rw [map_sub, aeval_C, map_mul, map_sub, aeval_X, aeval_C] at hh
    rw [mul_comm, ← hh, ← he]
    ring

theorem denominator_reduction {b a : A} (hb : b ∈ Algebra.adjoin k {x,u})
    (ha : a ∈ Algebra.adjoin k {x,u}) (he : b*(u-algebraMap k A r) = x*a)
    (ε : A →ₐ[k] k) (hx : ε x = 0) (hu : ε u = r)
    (hf : f ∈ Algebra.adjoin k {x,u}) :
    ∃ t ∈ Algebra.adjoin k {x,u}, b*(f-algebraMap k A (ε f)) = x*t := by
  let S := Algebra.adjoin k {x,u}
  induction hf using Algebra.adjoin_induction with
  | mem t ht =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl|rfl
    · exact ⟨b,hb,by rw [hx, map_zero, sub_zero, mul_comm]⟩
    · exact ⟨a,ha,by rw [hu, he]⟩
  | algebraMap c => exact ⟨0,S.zero_mem,by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨v,hv,he₁⟩ := hy
    obtain ⟨w,hw,he₂⟩ := hz
    refine ⟨v+w,S.add_mem hv hw,?_⟩
    rw [map_add, map_add, mul_add x, ← he₁, ← he₂]
    ring
  | mul y z _ hz h h' =>
    obtain ⟨v,hv,he₁⟩ := h
    obtain ⟨w,hw,he₂⟩ := h'
    refine ⟨v*z+w*algebraMap k A (ε y), S.add_mem (S.mul_mem hv hz)
      (S.mul_mem hw (S.algebraMap_mem _)),?_⟩
    rw [map_mul, map_mul, mul_add x, ← mul_assoc, ← he₁, ← mul_assoc x, ← he₂]
    ring

end KorasRussell.Cylinders.Coordinates
