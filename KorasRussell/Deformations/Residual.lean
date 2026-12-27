module

public import KorasRussell.Deformations.FirstOrder
public import KorasRussell.Deformations.Realization

/-! # The obstruction ideal and the coefficient of a weighted displacement -/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] {p q : ℕ}

def residual (k : Type*) [CommRing k] (p q : ℕ) : Ideal (Ambient k) :=
  Ideal.span {X 0,X 2^(p-1),X 3^(q-1)}

theorem residual_x : (X 0 : Ambient k) ∈ residual k p q := Ideal.subset_span (by simp)

theorem residual_z : (X 2^(p-1) : Ambient k) ∈ residual k p q := Ideal.subset_span (by simp)

theorem residual_t : (X 3^(q-1) : Ambient k) ∈ residual k p q := Ideal.subset_span (by simp)

theorem residual_one (p q : ℕ) (E : Ambient k) (U V : Ambient k)
    (Q : Trio k) (hQ : originValue Q ≠ 0) :
    ∃ B, E+B*(X 2*U+X 3*V-at3 Q (X 0) (X 2) (X 3)) ∈ residual k p q := by
  let W := X 2*U+X 3*V-at3 Q (X 0) (X 2) (X 3)
  let s : Set (Ambient k) := {X 0,X 2^(p-1),X 3^(q-1)}
  have top : Ideal.span (insert W s) = ⊤ := by
    by_contra ht
    obtain ⟨I,hI,hi⟩ := Ideal.exists_le_maximal _ ht
    let π := Ideal.Quotient.mkₐ k I
    have H := Ideal.span_le.mp hi
    have ha : π (X 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (H (by simp [s]))
    have hb : π (X 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI.isPrime.mem_of_pow_mem (p-1) (H (by simp [s])))
    have hc : π (X 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (hI.isPrime.mem_of_pow_mem (q-1) (H (by simp [s])))
    have hw : π W = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (H (by simp))
    have hu : at3 Q (0 : Ambient k ⧸ I) 0 0 = algebraMap k _ (originValue Q) := by
      have H' := map_at3 (Algebra.ofId k (Ambient k ⧸ I)) Q 0 0 0
      rw [map_zero] at H'
      exact H'.symm
    rw [show W = _ from rfl,map_sub,map_add,map_mul,map_mul,map_at3,ha,hb,hc,hu] at hw
    have := (Ideal.Quotient.isDomain_iff_prime I).mpr hI.isPrime
    have Hne := (map_ne_zero_iff _ (algebraMap k (Ambient k ⧸ I)).injective).mpr hQ
    exact Hne (by simpa using hw)
  exact (Ideal.mem_span_insert' E W s).mp (by rw [top]; exact Submodule.mem_top)

theorem slope (Q : Trio k) :
    ∃ U V : Ambient k, ∀ r A B : Ambient k, ∃ E : Ambient k,
      at3 Q (X 0) (X 2+r*A) (X 3+r*B) = at3 Q (X 0) (X 2) (X 3) +
        r*(U*A+V*B+r*E) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,0,fun r A B => ⟨0,?_⟩⟩
    simp [at3]
  | add Q P hQ hP =>
    obtain ⟨U,V,h⟩ := hQ
    obtain ⟨U',V',h'⟩ := hP
    refine ⟨U+U',V+V',fun r A B => ?_⟩
    obtain ⟨E,hE⟩ := h r A B
    obtain ⟨F,hF⟩ := h' r A B
    refine ⟨E+F,?_⟩
    unfold at3 at *
    rw [map_add,map_add,hE,hF]
    ring
  | mul_X Q i hQ =>
    obtain ⟨U,V,h⟩ := hQ
    have H (U' V' : Ambient k)
        (hv : ∀ r A B : Ambient k, at3 (X i : Trio k) (X 0) (X 2+r*A) (X 3+r*B) =
          at3 (X i : Trio k) (X 0) (X 2) (X 3) + r*(U'*A+V'*B)) :
        ∃ D G : Ambient k, ∀ r A B : Ambient k, ∃ E : Ambient k,
          at3 (Q * X i) (X 0) (X 2+r*A) (X 3+r*B) = at3 (Q * X i) (X 0) (X 2) (X 3) +
            r*(D*A+G*B+r*E) := by
      let F : Ambient k := at3 Q (X 0) (X 2) (X 3)
      let L : Ambient k := at3 (X i : Trio k) (X 0) (X 2) (X 3)
      refine ⟨U*L+U'*F,V*L+V'*F,fun r A B => ?_⟩
      obtain ⟨E,hE⟩ := h r A B
      have hh := hv r A B
      refine ⟨E*L+(U*A+V*B+r*E)*(U'*A+V'*B),?_⟩
      unfold L F
      unfold at3 at hE hh ⊢
      rw [map_mul,map_mul,hE,hh]
      ring
    fin_cases i
    · exact H 0 0 (fun r A B => by simp [at3])
    · exact H 1 0 (fun r A B => by simp [at3])
    · exact H 0 1 (fun r A B => by simp [at3])

end KorasRussell.Deformations
