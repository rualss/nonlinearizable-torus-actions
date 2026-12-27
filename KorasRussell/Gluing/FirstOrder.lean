module

public import KorasRussell.Gluing.FiniteLattice
public import ComplexityTwo.Dilation

/-!
# First derivatives of finite approximations

The columns of the matrix are gradients of polynomials. To differentiate
an inverse given only to finite precision, it suffices to show that all
gradients of the generated algebra lie in the column span.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing

open MvPolynomial Matrix

abbrev Poly (n : ℕ) (A : Type*) [CommRing A] := MvPolynomial (Fin n) A

variable {A : Type*} [CommRing A] {n : ℕ}

def grad (p : Poly n A) : Fin n → A := fun i => eval 0 (pderiv i p)

@[simp] theorem grad_C (a : A) : grad (C a : Poly n A) = 0 := by
  ext j
  simp [grad]

@[simp] theorem grad_X (i : Fin n) : grad (X i : Poly n A) = Pi.single i 1 := by
  ext j
  simp [grad, pderiv_X, Pi.single_apply, eq_comm]

@[simp] theorem grad_add (p q : Poly n A) : grad (p + q) = grad p + grad q := by
  ext j
  simp [grad]

@[simp] theorem grad_mul (p q : Poly n A) :
    grad (p * q) = eval 0 p • grad q + eval 0 q • grad p := by
  ext j
  simp [grad, Derivation.leibniz, smul_eq_mul]

@[simp] theorem grad_C_mul (a : A) (p : Poly n A) : grad (C a * p) = a • grad p := by
  rw [grad_mul, grad_C, smul_zero, add_zero, eval_C]

/-- Matrix with prescribed columns. -/
def columns (v : Fin n → Fin n → A) : Mat n A := Matrix.of fun i j => v j i

@[simp] theorem columns_single (v : Fin n → Fin n → A) (j : Fin n) :
    columns v *ᵥ Pi.single j 1 = v j := by
  rw [Matrix.mulVec_single_one]
  rfl

def jac (P : Fin n → Poly n A) : Mat n A := columns fun j => grad (P j)

theorem grad_aeval (P : Fin n → Poly n A) (H : Poly n A) :
    ∃ z, jac P *ᵥ z = grad (aeval P H) := by
  induction H using MvPolynomial.induction_on with
  | C a => exact ⟨0, by rw [aeval_C, algebraMap_eq, grad_C, Matrix.mulVec_zero]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a+b, by rw [Matrix.mulVec_add, ha, hb, map_add, grad_add]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨eval 0 (aeval P p) • Pi.single i 1 + eval 0 (P i) • a, ?_⟩
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ha, map_mul, aeval_X, grad_mul]
    rw [jac, columns_single]

/-- Extract a cleared right inverse from an approximate polynomial inverse.
The approximation is required only modulo `x^(m+l+1)`. -/
theorem inverse_jet (x : A) (m l : ℕ) (P : Fin n → Poly n A)
    (h : ∀ i, ∃ H : Poly n A, C (x^(m+l+1)) ∣ aeval P H - C (x^m) * X i) :
    ∃ U D : Mat n A, jac P * U = x^m • D ∧
      (Ideal.Quotient.mk (Ideal.span {x})).mapMatrix D = 1 := by
  choose H V hV using h
  choose z hz using fun i => grad_aeval P (H i)
  let d (i : Fin n) : Fin n → A := Pi.single i 1 + x^(l+1) • grad (V i)
  refine ⟨columns z, columns d, ?_, ?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, columns_single, hz, Matrix.smul_mulVec, columns_single]
    have hi := sub_eq_iff_eq_add'.mp (hV i)
    rw [hi, grad_add, grad_C_mul, grad_X, grad_C_mul]
    unfold d
    rw [smul_add, ← mul_smul, ← pow_add, Nat.add_assoc]
  · ext i j
    let π := Ideal.Quotient.mk (Ideal.span {x})
    have hx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    change π ((Pi.single j 1 : Fin n → A) i + x^(l+1) * grad (V j) i) = _
    simp [map_add, map_mul, map_pow, hx, Pi.single_apply, Matrix.one_apply]

/-- The linear form with coefficient vector `c` in the standard variables. -/
def form (c : Fin n → A) : Poly n A := ∑ i, C (c i) * X i

@[simp] theorem form_single (i : Fin n) : form (Pi.single i (1 : A)) = X i := by
  simp [form, Pi.single_apply]

theorem form_smul (a : A) (v : Fin n → A) : form (a • v) = C a * form v := by
  simp [form, Finset.mul_sum, mul_assoc]

def combination (v : Fin n → A) (P : Fin n → Poly n A) : Poly n A :=
  ∑ i, C (v i) * P i

theorem grad_combination (v : Fin n → A) (P : Fin n → Poly n A) :
    grad (combination v P) = jac P *ᵥ v := by
  funext j
  simp [grad, combination, jac, columns, Matrix.mulVec, dotProduct, mul_comm]

/-- Substitution that dilates all the free variables by the same element. -/
def scale (s : A) : Poly n A →ₐ[A] Poly n A :=
  aeval (fun i => C s * X i)

@[simp] theorem scale_X (s : A) (i : Fin n) : scale s (X i) = C s * X i := aeval_X _ _

@[simp] theorem scale_C (s a : A) : scale (n := n) s (C a) = C a :=
  (scale (n := n) s).commutes a

theorem taylor (s : A) (p : Poly n A) :
    (C s)^2 ∣ scale s p - C (eval 0 p) - C s * form (grad p) := by
  have hc (q : Poly n A) :
      eval 0 (MvPolynomial.map (C : A →+* Poly n A) q) = C (eval 0 q) := by
    rw [eval_map, eval₂_comp]
    simp [Function.comp_def]
  have hl : ComplexityTwo.Dilation.linear X (MvPolynomial.map (C : A →+* Poly n A) p) =
      form (grad p) := by
    simp [ComplexityTwo.Dilation.linear, form, grad, pderiv_map, mul_comm]
  have he : eval ((C s : Poly n A) • (X : Fin n → Poly n A)) (MvPolynomial.map (C : A →+* Poly n A) p) = scale s p := by
    rw [eval_map, scale, aeval_def, algebraMap_eq]
    rfl
  have h := ComplexityTwo.Dilation.taylor (C s) X (MvPolynomial.map (C : A →+* Poly n A) p)
  rwa [he, hc, hl] at h

/-- After multiplying by a lattice column, just one linear form survives
the dilation and division. No formal differentiation of a completed ring
is needed. -/
theorem first_order (x : A) (m l : ℕ) (hl : m < l)
    (P : Fin n → Poly n A) (v w : Fin n → A) (h : jac P *ᵥ v = x^m • w) :
    let F := combination v P
    C (x^(m+l+1)) ∣ scale (x^l) F - C (eval 0 F) - C (x^(m+l)) * form w := by
  intro F
  have hd : C (x^(m+l+1)) ∣ (C (x^l) : Poly n A)^2 := by
    rw [← map_pow, ← pow_mul]
    exact map_dvd _ (pow_dvd_pow _ (by omega))
  have ht := hd.trans (taylor (x^l) F)
  have hg : grad F = x^m • w := (grad_combination v P).trans h
  rwa [hg, form_smul, ← mul_assoc, ← map_mul, ← pow_add, Nat.add_comm l m] at ht

end KorasRussell.Gluing
