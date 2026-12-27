module

public import KorasRussell.RelativeCancellation.Homogeneous.Initial

/-!
# The polynomial of least weight

Group the terms of a univariate polynomial with marked coefficients by
the sum of the coefficient's initial weight and the variable's weight.
The first group is a nonzero polynomial before substitution.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous.Scaling

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
variable {ρ : Scaling k B} {u v w t : B} {a b d : ℕ}

theorem initial_polynomial (hρ : ρ.Graded) (hu : ρ.Pure u a) (hv : ρ.Pure v b)
    (hw : ρ.Starts w d t) (P : Polynomial (base k u v)) (hp : P ≠ 0) :
    ∃ (n : ℕ) (Q : Polynomial (base k u v)), Q ≠ 0 ∧
      ρ.Starts (aeval w P) n (aeval t Q) ∧
      ∀ i, Q.coeff i ≠ 0 → ∃ j : ℕ, j+d*i = n ∧ ρ.Pure (Q.coeff i) j := by
  classical
  let R := base k u v
  let c (i : ℕ) : B := P.coeff i
  let b (i : ℕ) : ℕ := (ρ.map (c i)).natTrailingDegree
  let m (i : ℕ) := b i + d*i
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image P.support m (support_nonempty.mpr hp)
  let n := m i₀
  let z (i : ℕ) : R := ⟨(ρ.map (c i)).coeff (b i), base_coeff hu hv (P.coeff i).property _⟩
  let h (i : ℕ) : R := if m i = n then z i else 0
  let Q : Polynomial R := ∑ i ∈ P.support, monomial i (h i)
  have hc (i : ℕ) : Q.coeff i = if i ∈ P.support then h i else 0 := by
    unfold Q
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_monomial_apply, Finset.sum_ite_eq]
  have hQ : Q ≠ 0 := by
    have hn : c i₀ ≠ 0 := fun h =>
      (mem_support_iff.mp hi₀) (Subtype.ext h)
    have hne : ρ.map (c i₀) ≠ 0 := by
      intro hzero
      exact hn (by rw [← ρ.eval_one (c i₀), hzero, eval_zero])
    intro hzero
    have hh := hc i₀
    rw [hzero, coeff_zero, ite_eq_left hi₀, show h i₀ = z i₀ from ite_eq_left rfl] at hh
    exact (coeff_natTrailingDegree_ne_zero.mpr hne)
      (congrArg (fun r : R => (r : B)) hh.symm)
  refine ⟨n,Q,hQ,?_,?_⟩
  · have hh (i : ℕ) (hi : i ∈ P.support) :
        ρ.Starts (c i * w^i) n ((h i : B)*t^i) := by
      have ht : ρ.Starts (c i) (b i) (z i : B) :=
        ρ.starts_of_coeff _ _ (fun j hj => coeff_eq_zero_of_lt_natTrailingDegree hj)
      have hd := ht.mul (hw.pow i)
      change ρ.Starts (c i * w^i) (m i) ((z i : B)*t^i) at hd
      by_cases he : m i = n
      · rw [show h i = z i from ite_eq_left he, ← he]
        exact hd
      · rw [show h i = 0 from ite_eq_right he, Subalgebra.coe_zero, zero_mul]
        exact hd.drop (lt_of_le_of_ne (hmin i hi) (Ne.symm he))
    have h₁ : aeval w P = ∑ i ∈ P.support, c i * w^i := by
      conv => lhs; rw [P.as_sum_support_C_mul_X_pow]
      simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X]
      rfl
    have h₂ : aeval t Q = ∑ i ∈ P.support, (h i : B)*t^i := by
      unfold Q
      simp only [map_sum, aeval_monomial]
      rfl
    rw [h₁,h₂]
    exact Starts.sum _ _ _ hh
  · intro i hi
    have he : Q.coeff i = z i ∧ m i = n := by
      by_cases hm : m i = n
      · by_cases hs : i ∈ P.support
        · exact ⟨by rw [hc, ite_eq_left hs]; exact ite_eq_left hm, hm⟩
        · exact (hi (by rw [hc, ite_eq_right hs])).elim
      · exact (hi (by rw [hc]; simp [h,hm])).elim
    exact ⟨b i,he.2,by rw [he.1]; exact hρ (c i) _⟩

end KorasRussell.Relative.Homogeneous.Scaling
