module

public import KorasRussell.Cylinders.Bases.Axis
public import KorasRussell.Cylinders.Bases.Nonpolynomial

/-!
# Non-polynomiality of the unstabilized hypersurface

Every partial derivative is locally nilpotent on a polynomial algebra.
No nonconstant polynomial over a characteristic-zero field can lie in
all their kernels. On the threefold the class of x has exactly that property.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell
namespace Bases

section
variable {k : Type*} [Field k] {p q d : ℕ}

theorem chain_rule {A : Type*} [CommRing A] [Algebra k A] (π : Ambient k →ₐ[k] A)
    (D : Derivation k A A) (f : Ambient k) :
    D (π f) = π (pderiv 0 f) * D (π (X 0)) + π (pderiv 1 f) * D (π (X 1)) +
      π (pderiv 2 f) * D (π (X 2)) + π (pderiv 3 f) * D (π (X 3)) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [show π (C c) = algebraMap k _ c from π.commutes c, D.map_algebraMap]
    simp
  | add f g hf hg =>
    rw [map_add, map_add, hf, hg]
    simp only [map_add]
    ring
  | mul_X f i hf =>
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, hf]
    simp only [pderiv_mul, map_add, map_mul]
    fin_cases i <;> simp <;> ring

variable [CharZero k]

theorem degree_zero_of_pderiv {σ : Type*} {f : MvPolynomial σ k}
    {i : σ} (h : pderiv i f = 0) : degreeOf i f = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  by_contra! hpos
  let v := m - Finsupp.single i 1
  have he := coeff_pderiv (i := i) f v
  rw [h, show v + Finsupp.single i 1 = m from Finsupp.sub_add_single_one_cancel hpos.ne'] at he
  have hn : (v i : k)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (v i)
  exact mul_ne_zero (mem_support_iff.mp hm) hn he.symm

end

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Pull a locally nilpotent derivation across an algebra equivalence. -/
theorem pullback_lnd (φ : A ≃ₐ[k] B) {D : Derivation k B B} (hn : LND.LocallyNilpotent D) :
    ∃ E : Derivation k A A, LND.LocallyNilpotent E ∧ Function.Semiconj φ E D := by
  have h (b : B) (hb : φ.symm b = 0) : φ.symm (D b) = 0 := by
    have hu := (map_eq_zero_iff _ φ.symm.injective).mp hb
    rw [hu, map_zero, map_zero]
  let E : Derivation k A A := Derivation.liftOfSurjective φ.symm.surjective (d := D) h
  have he : Function.Semiconj φ E D := by
    intro a
    obtain ⟨b, rfl⟩ := φ.symm.surjective a
    rw [show E (φ.symm b) = φ.symm (D b) from
      Derivation.liftOfSurjective_apply φ.symm.surjective h b,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  refine ⟨E, fun a => ?_, he⟩
  obtain ⟨n, hn⟩ := hn (φ a)
  exact ⟨n, φ.injective ((he.iterate_right n a).trans (hn.trans (map_zero φ).symm))⟩

theorem x_not_scalar {K : Type*} [Field K] (p q d : ℕ) (c : K) :
    KR.x K p q d ≠ algebraMap K _ c := by
  intro h
  have he : (X 0 : Ambient K) = C c :=
    proj_injective_on_base (p := p) (q := q) (d := d) NoY.x (NoY.scalar c)
      (h.trans ((KR.proj K p q d).commutes c).symm)
  have := congrArg (degreeOf 0) he
  rw [degreeOf_X_self, degreeOf_C] at this
  exact one_ne_zero this

end Bases

/-- The unstabilized Koras–Russell ring is not a polynomial algebra. -/
theorem kr_notPolynomial (k : Type*) [Field k] [CharZero k] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (ι : Type*) :
    ¬ Nonempty (KR k p q d ≃ₐ[k] MvPolynomial ι k) := by
  rintro ⟨φ⟩
  let f := φ (KR.x k p q d)
  have hf : f.vars = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨D, hn, h⟩ := Bases.pullback_lnd φ (Bases.partial_nilpotent k i)
    have he : pderiv i f = 0 :=
      (h (KR.x k p q d)).symm.trans (by rw [kr_lnd_x k p q d hp hq hc hd D hn, map_zero])
    exact (mem_vars_iff_degreeOf_ne_zero.mp hi) (Bases.degree_zero_of_pderiv he)
  apply Bases.x_not_scalar p q d (f.coeff 0)
  apply φ.injective
  rw [φ.commutes]
  exact vars_eq_empty_iff_eq_C.mp hf

end KorasRussell
