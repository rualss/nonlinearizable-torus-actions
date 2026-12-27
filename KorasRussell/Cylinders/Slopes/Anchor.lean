module

public import KorasRussell.Cylinders.Slopes.Form
public import KorasRussell.Cylinders.Bases.Coordinates

/-!
# A second coordinate of strictly positive weight

If every generator had nonpositive weight, so would y. Choose one
positive coordinate and a nonzero partial derivative annihilating both
it and the coordinate under test.
-/

public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases
open KorasRussell.LND

namespace KorasRussell.Cylinders.Slopes

variable {k : Type*} [Field k] {p q d N M : ℕ}

theorem anchor (hp : 2 ≤ p) (hd : 2 ≤ d) (hc : M*p*q < N)
    (φ : source k p q d ≃ₐ[k] MvPolynomial (Fin 4) k) :
    ∃ i : Fin 4, ¬ ∃ u, Form N M 0 (φ.symm (X i)) u := by
  by_contra! h
  have ha (P : Ambient k) : ∃ u, Form N M 0 (φ.symm P) u := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [C_eq_algebraMap,φ.symm.commutes]
      exact ⟨_,Form.scalar _⟩
    | add f g hf hg =>
      obtain ⟨u,hu⟩ := hf
      obtain ⟨v,hv⟩ := hg
      rw [map_add]
      exact ⟨_,hu.add hv⟩
    | mul_X f i hf =>
      obtain ⟨u,hu⟩ := hf
      obtain ⟨v,hv⟩ := h i
      rw [map_mul]
      exact ⟨_,by simpa only [add_zero] using hu.mul hv⟩
  obtain ⟨u,hu⟩ := ha (φ (Polynomial.C (KR.y k p q d)))
  rw [AlgEquiv.symm_apply_apply] at hu
  have he := Form.unique hc (Form.generator (k := k) (p := p) (q := q) (d := d) 1)
    (hu.weaken (pole_y_pos hd hc))
  exact Polynomial.C_ne_zero.mpr (cone_generator_ne_zero hp _) he

theorem positive_form (hp : 2 ≤ p) {a : source k p q d}
    (h : ¬ ∃ u, Form N M 0 a u) :
    ∃ r u, Form N M r a u ∧ u ≠ 0 ∧ Polynomial.C (coord k p q d 1) ∣ u := by
  obtain ⟨f,hf,rfl⟩ := chart_reduced (p := p) (π := KR.proj k p q d)
    (original_reduced (by omega)) a
  have hn : f ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact h ⟨0,Form.zero⟩
  obtain ⟨r,g,hfg,hg⟩ := Leading.exists_nonzero (pole p q d N M) hn
  have hl : Form N M r (chart (KR.proj k p q d) f) (chart (coneProj k p q d) g) :=
    ⟨f,g,hfg,rfl,rfl⟩
  have hr : 0 < r := by
    by_contra! he
    rcases he.eq_or_lt with rfl|hlt
    · exact h ⟨_,hl⟩
    · exact h ⟨_,hl.weaken hlt⟩
  refine ⟨r,_,hl,chart_nonzero (by omega) hg ?_,?_⟩
  · exact (degreeOf_lt_iff (by omega : 0 < p)).mpr fun i hi =>
      (degreeOf_lt_iff (by omega : 0 < p)).mp hf i (hfg.subset hi)
  · change Polynomial.C (coneProj k p q d (X 1)) ∣ chart (coneProj k p q d) g
    rw [← chart_succ]
    exact map_dvd _ (positive_factor hfg.homogeneous hr)

theorem two_partials {A : Type*} [CommRing A] [Algebra k A]
    (φ : A ≃ₐ[k] MvPolynomial (Fin 4) k) (i : Fin 4) :
    ∃ D : Derivation k A A, LocallyNilpotent D ∧ D ≠ 0 ∧
      D (φ.symm (X 0)) = 0 ∧ D (φ.symm (X i)) = 0 := by
  obtain ⟨j,hj,hij⟩ := (by decide : ∀ i : Fin 4, ∃ j, (0 : Fin 4) ≠ j ∧ i ≠ j) i
  obtain ⟨D,hn,hD⟩ := pullback_lnd φ (partial_nilpotent k j)
  have he (r : Fin 4) : φ (D (φ.symm (X r))) = pderiv j (X r) := by
    rw [hD _,φ.apply_symm_apply]
  refine ⟨D,hn,?_,φ.injective (by rw [he,pderiv_X_of_ne hj,map_zero]),
    φ.injective (by rw [he,pderiv_X_of_ne hij,map_zero])⟩
  intro hd
  have hu := he j
  rw [hd,zero_apply,map_zero,pderiv_X_self] at hu
  exact zero_ne_one hu

end KorasRussell.Cylinders.Slopes
