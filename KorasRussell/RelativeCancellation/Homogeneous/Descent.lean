module

public import KorasRussell.RelativeCancellation.Homogeneous.Residues

/-! Iterated descent from path comparisons to the marked subalgebra. -/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

universe u

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B]

omit [CharZero k] in
theorem evaluate_mem {A : Subalgebra k B} {x : B} (hx : x ∈ A) (p : k[X]) : aeval x p ∈ A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
    exact A.mul_mem (A.algebraMap_mem _) (A.pow_mem hx n)

omit [CharZero k] in
theorem glue_residues [DecompositionMonoid B] {u v p : B}
    (ε : B →ₐ[k] k) (hu : ε u = 0) (hv : ε v = 0) (hc : IsRelPrime u v)
    {P Q : k[X]} (hP : v ∣ p - aeval (-u) P) (hQ : u ∣ p - aeval v Q) :
    ∃ a ∈ Algebra.adjoin k ({u,v} : Set B), u*v ∣ p-a := by
  let A := Algebra.adjoin k ({u,v} : Set B)
  have he {t : B} (ht : ε t = 0) {b : B} (hb : t ∣ b) : ε b = 0 := by
    have hh := map_dvd ε hb
    rwa [ht, zero_dvd_iff] at hh
  have hp0 := he hv hP
  have hq0 := he hu hQ
  rw [map_sub, ← aeval_algHom_apply, map_neg, hu, neg_zero, sub_eq_zero, coe_aeval_eq_eval] at hp0
  rw [map_sub, ← aeval_algHom_apply, hv, sub_eq_zero, coe_aeval_eq_eval] at hq0
  have heq : aeval (0 : B) P = aeval (0 : B) Q := by
    have h := congrArg (algebraMap k B) (hp0.symm.trans hq0)
    rwa [← aeval_algebraMap_apply_eq_algebraMap_eval,
      ← aeval_algebraMap_apply_eq_algebraMap_eval, map_zero] at h
  have h₁ : v ∣ aeval v Q - aeval (0 : B) Q := by
    simpa only [sub_zero] using sub_dvd_aeval_sub v 0 Q
  have h₂ : u ∣ aeval (-u) P - aeval (0 : B) P := by
    simpa only [sub_zero, neg_dvd] using sub_dvd_aeval_sub (-u) 0 P
  have hm : -u ∈ A := A.neg_mem (Algebra.subset_adjoin (by simp))
  have hn : v ∈ A := Algebra.subset_adjoin (by simp)
  refine ⟨aeval v Q + (aeval (-u) P - aeval (0 : B) P),
    A.add_mem (evaluate_mem hn Q) (A.sub_mem (evaluate_mem hm P) (evaluate_mem A.zero_mem P)), ?_⟩
  apply hc.mul_dvd
  · rw [← sub_sub]
    exact dvd_sub hQ h₂
  · rw [heq, show p - (aeval v Q + (aeval (-u) P - aeval (0 : B) Q)) =
       (p-aeval (-u) P) - (aeval v Q - aeval (0 : B) Q) by ring]
    exact dvd_sub hP h₁

variable [IsAlgClosed k] {m r n N : ℕ} {p : Cylinder k n}

theorem Contact.descend (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p N) :
    ∃ a ∈ Algebra.adjoin k ({U k n m, V k n m r} : Set (Cylinder k n)),
      speed k n m r ^ N ∣ p-a := by
  let A := Algebra.adjoin k ({U k n m, V k n m r} : Set (Cylinder k n))
  induction N generalizing p with
  | zero => exact ⟨0,A.zero_mem, by rw [pow_zero]; exact one_dvd _⟩
  | succ N ih =>
    obtain ⟨P,hP⟩ := h.residueV hm hr
    obtain ⟨Q,hQ⟩ := h.residueU hm hr
    let ε := point (k := k) 0 0 0 (0 : Fin n → k)
    have hu : ε (U k n m) = 0 := by simp [ε, point_U, Model.first, zero_pow (show m ≠ 0 by omega)]
    have hv : ε (V k n m r) = 0 := (sectionY (k := k) m hr 0).2.2
    obtain ⟨a,ha,q,hq⟩ := glue_residues ε hu hv (U_relPrime_V _ _ _ _ (by omega) (by omega)) hP hQ
    have hbase : p - U k n m * V k n m r * q ∈ A := by
      rwa [← hq, sub_sub_cancel]
    obtain ⟨b,hb,hb'⟩ := ih (h.step hbase)
    have hf : speed k n m r ∈ A := A.mul_mem (Algebra.subset_adjoin (by simp))
      (Algebra.subset_adjoin (by simp))
    refine ⟨a+speed k n m r*b, A.add_mem ha (A.mul_mem hf hb), ?_⟩
    rw [speed, ← sub_sub, hq, ← mul_sub, pow_succ']
    exact mul_dvd_mul_left _ hb'

end KorasRussell.Relative.Homogeneous
