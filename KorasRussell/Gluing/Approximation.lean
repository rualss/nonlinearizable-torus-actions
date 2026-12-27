module

public import KorasRussell.Gluing.Divisor
public import KorasRussell.Gluing.FirstOrder

/-!
# Approximation at the zero section

The free coordinates of an open presentation may have denominators. Once
cleared, the inverse polynomial expressions for the original variables
give an approximate inverse to every sufficiently accurate representative.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing
open MvPolynomial ComplexityTwo.Gluing

variable {A R : Type*} [CommRing A] [CommRing R] {n : ℕ}

theorem Covers.common {x : A} {f : A →+* R} (h : Covers (f x) f)
    (b : Fin n → R) :
    ∃ m : ℕ, ∀ i, ∃ a : A, f a = f x ^ m * b i := by
  choose m a ha using fun i => h (b i)
  obtain ⟨N, hN⟩ := (Set.finite_range m).bddAbove
  refine ⟨N, fun i => ⟨x^(N - m i) * a i, ?_⟩⟩
  rw [map_mul, map_pow, ha, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (hN (Set.mem_range_self i))]

theorem scale_covers (t : R) (l : ℕ) :
    Covers (C t) (scale (n := n) (t^l)).toRingHom := by
  let f := (scale (n := n) (t^l)).toRingHom
  have he : f (C t) = C t := scale_C _ _
  have hx (i : Fin n) : X i ∈ reached (C t) f :=
    ⟨l, X i, by rw [he, ← map_pow]; exact scale_X _ _⟩
  intro b
  rw [← he]
  change b ∈ reached (C t) f
  induction b using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by rw [pow_zero, one_mul]; exact scale_C _ _⟩
  | add p q hp hq => exact Subring.add_mem _ hp hq
  | mul_X p i hp => exact Subring.mul_mem _ hp (hx i)

theorem eval_comp {S : Type*} [CommRing S] (f : A →+* R) (u : Fin n → R) (g : R →+* S) :
    g.comp (eval₂Hom f u) = eval₂Hom (g.comp f) (g ∘ u) := by
  apply MvPolynomial.ringHom_ext <;> intro i <;>
    simp only [RingHom.comp_apply, eval₂Hom_X', eval₂Hom_C, Function.comp_apply]

theorem covers_scaled {t : R} {f : A →+* Poly n R} {u : Fin n → Poly n R}
    (ho : Covers (C t) (eval₂Hom f u)) (l : ℕ) :
    let σ := (scale (n := n) (t^l)).toRingHom
    Covers (C t) (eval₂Hom (σ.comp f) (σ ∘ u)) := by
  intro σ
  have hs : Covers (σ (C t)) σ := by rw [show σ (C t) = C t from scale_C _ _]; exact scale_covers _ _
  have h := ho.comp hs
  rwa [eval_comp, show σ (C t) = C t from scale_C _ _] at h

theorem eval_aeval (f : A →+* R) (u : Fin n → R) (P : Fin n → Poly n A) (H : Poly n A) :
    eval₂Hom f u (aeval P H) = eval₂Hom f (eval₂Hom f u ∘ P) H := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [aeval_C, algebraMap_eq, eval₂Hom_C, eval₂Hom_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval₂Hom_X']; rfl

variable {x : A} {t : R} {f : A →+* Poly n R} {u : Fin n → Poly n R}

/-- The original variables have a common choice of denominator. -/
theorem inverse_powers (hf : f x = C t) (ho : Covers (C t) (eval₂Hom f u)) :
    ∃ m : ℕ, ∀ i : Fin n, ∃ H : Poly n A, eval₂Hom f u H = C (t^m) * X i := by
  have he : eval₂Hom f u (C x) = C t := (eval₂Hom_C _ _ _).trans hf
  rw [← he] at ho
  obtain ⟨m, hm⟩ := ho.common (X : Fin n → Poly n R)
  simp only [he, ← map_pow] at hm
  exact ⟨m, hm⟩

theorem approximate (hf : f x = C t)
    (hcl : Closed (C x) (eval₂Hom f (X : Fin n → Poly n R)))
    (u : Fin n → Poly n R) (N : ℕ) :
    ∃ P : Fin n → Poly n A, ∀ i, C (t^N) ∣ u i - eval₂Hom f X (P i) := by
  have H := (modPow_surj_iff _ _ N).mp (lift_special_surj _ _ hcl.2 N)
  rw [eval₂Hom_C, hf, ← map_pow] at H
  exact Classical.skolem.mp fun i => H (u i)

theorem inverse_approximation (hf : f x = C t) (ht : IsLeftRegular (C t : Poly n R))
    (hcl : Closed (C x) (eval₂Hom f (X : Fin n → Poly n R)))
    {P : Fin n → Poly n A} {N m : ℕ}
    (hp : ∀ i, C (t^N) ∣ u i - eval₂Hom f X (P i))
    (hi : ∀ i : Fin n, ∃ H : Poly n A, eval₂Hom f u H = C (t^m) * X i) :
    ∀ i, ∃ H : Poly n A, C (x^N) ∣ aeval P H - C (x^m) * X i := by
  have he : eval₂Hom f (X : Fin n → Poly n R) (C x) = C t := (eval₂Hom_C _ _ _).trans hf
  have ht' : IsLeftRegular (eval₂Hom f (X : Fin n → Poly n R) (C x)) := he.symm ▸ ht
  have h := (modPow_inj_iff _ _ N).mp (lift_special_inj _ _ ht' hcl.1 N)
  intro i
  obtain ⟨H, hH⟩ := hi i
  refine ⟨H, ?_⟩
  rw [map_pow]
  apply h
  rw [he, ← map_pow, map_sub, eval_aeval, map_mul, eval₂Hom_C, map_pow f, hf, ← map_pow,
    eval₂Hom_X', ← hH]
  exact dvd_sub_comm.mpr (congr_eval₂ (fun a => by simp) hp H)

theorem scale_eval (hf : f x = C t) (l : ℕ) (p : Poly n A) :
    let σ := (scale (n := n) (t^l)).toRingHom
    σ (eval₂Hom f X p) = eval₂Hom (σ.comp f) X (scale (x^l) p) := by
  intro σ
  have hC (a : R) : σ (C a) = C a := scale_C _ _
  induction p using MvPolynomial.induction_on with
  | C a => rw [scale_C, eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, eval₂Hom_X', map_mul, scale_X, map_mul, map_mul,
      eval₂Hom_C, RingHom.comp_apply, map_pow, hf, ← map_pow, hC, eval₂Hom_X']
    exact congrArg (_ * ·) (scale_X _ _)

end KorasRussell.Gluing
