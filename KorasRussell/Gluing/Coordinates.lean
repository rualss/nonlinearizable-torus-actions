module

public import KorasRussell.Gluing.Approximation

/-! # The two coordinate tests for a normalized polynomial map -/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing

open MvPolynomial Matrix ComplexityTwo.Projective

variable {A R : Type*} [CommRing A] [CommRing R] {n : ℕ}

theorem dvd_sub_trans {a b c s : R} (h : s ∣ a-b) (g : s ∣ b-c) : s ∣ a-c := by
  simpa only [sub_add_sub_cancel] using dvd_add h g

def weight (f : A →+* R) (v : Fin n → A) (u : Fin n → R) : R :=
  ∑ i, f (v i) * u i

@[simp] theorem weight_single (f : A →+* R) (u : Fin n → R) (i : Fin n) :
    weight f (Pi.single i 1) u = u i := by
  simp [weight, Pi.single_apply]

theorem weight_smul (f : A →+* R) (v : Fin n → A) (u : Fin n → R) (a : A) :
    weight f (a • v) u = f a * weight f v u := by
  simp [weight, Finset.mul_sum, mul_assoc]

theorem weight_product (f : A →+* R) (M : Mat n A) (u : Fin n → R) (v : Fin n → A) :
    weight f v (fun j => weight f (M.col j) u) = weight f (M *ᵥ v) u := by
  simp only [weight, Matrix.mulVec, dotProduct, Matrix.col, Matrix.transpose_apply, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_eval (f : A →+* R) (v : Fin n → A) (u : Fin n → R) :
    eval₂Hom f u (form v) = weight f v u := by
  simp [form, weight]

theorem weight_congr {f : A →+* R} {s : R} {a b : Fin n → R}
    (h : ∀ i, s ∣ a i - b i) (v : Fin n → A) : s ∣ weight f v a - weight f v b := by
  unfold weight
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i _ => by rw [← mul_sub]; exact (h i).mul_left _

theorem weight_reduce (x : A) (f : A →+* R) (u : Fin n → R)
    {v w : Fin n → A} (h : reduce x n v = reduce x n w) :
    f x ∣ weight f v u - weight f w u := by
  unfold weight
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ => ?_
  rw [← sub_mul, ← map_sub]
  have hi : x ∣ v i - w i := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun h i))
  exact (map_dvd f hi).mul_right _

/-- If the normalized columns span modulo the parameter, then the
original closed isomorphism persists with the new free variables. -/
theorem closed_normalized [IsNoetherianRing A] (x : A) (f : A →+* Poly n R)
    (hc : Closed (C x) (eval₂Hom f (X : Fin n → Poly n R)))
    (W : Mat n A) (hw : ∀ y, ∃ z, reduce x n (W *ᵥ z) = reduce x n y)
    (γ : Fin n → Poly n R)
    (hg : ∀ i, f x ∣ γ i - weight f (W.col i) X) :
    Closed (C x) (eval₂Hom f γ) := by
  have ha (i : Fin n) : ∃ p : Poly n A, f x ∣ X i - eval₂Hom f γ p := by
    obtain ⟨v, hv⟩ := hw (Pi.single i 1)
    have h₁ := weight_congr (f := f) hg v
    rw [weight_product] at h₁
    have h₂ := weight_reduce x f (X : Fin n → Poly n R) hv
    rw [weight_single] at h₂
    exact ⟨form v, by rw [form_eval, dvd_sub_comm]; exact dvd_sub_trans h₁ h₂⟩
  choose P hP using ha
  apply hc.of_surj
  · rw [eval₂Hom_C, eval₂Hom_C]
  · intro b
    obtain ⟨a, h⟩ := ((closed_iff _ _).mp hc).2 b
    refine ⟨aeval P a, ?_⟩
    rw [eval₂Hom_C] at h ⊢
    rw [eval_aeval]
    exact dvd_sub_trans h (congr_eval₂ (fun r => by simp) hP a)

/-- The columns spanning a power of the parameter suffice on the
punctured line. Changes of origin and clearing denominators are allowed. -/
theorem open_normalized (x : A) (f : A →+* R) (u : Fin n → R)
    (ho : Covers (f x) (eval₂Hom f u))
    (P : Mat n A) (m : ℕ) (hp : ∀ y, ∃ z, P *ᵥ z = x^m • y)
    (γ : Fin n → R) (l : ℕ) (a : Fin n → A)
    (hg : ∀ i, f x ^ l * γ i = weight f (P.col i) u - f (a i)) :
    Covers (f x) (eval₂Hom f γ) := by
  let S := reached (C x) (eval₂Hom f γ)
  have hc (r : A) : f r ∈ S := by
    rw [← eval₂Hom_C f γ]
    exact reached_map _ _ _
  have hγ (i) : γ i ∈ S := by
    rw [← eval₂Hom_X' f γ i]
    exact reached_map _ _ _
  have hv (i) : weight f (P.col i) u ∈ S := by
    rw [← sub_add_cancel (weight f (P.col i) u) (f (a i)), ← hg]
    exact S.add_mem (S.mul_mem (S.pow_mem (hc x) _) (hγ i)) (hc _)
  apply ho.transfer (eval₂Hom_C f γ x)
  apply eval₂_mem _ _ hc
  intro i
  obtain ⟨v, h⟩ := hp (Pi.single i 1)
  have hw : weight f v (fun j => weight f (P.col j) u) ∈ S :=
    S.sum_mem fun j _ => S.mul_mem (hc _) (hv j)
  rw [weight_product, h, weight_smul, weight_single, map_pow] at hw
  apply reached_cancel _ _ m
  rw [eval₂Hom_C]
  exact hw

end KorasRussell.Gluing
