module

public import KorasRussell.Cylinders.Linear.TopDerivation
public import KorasRussell.Cylinders.Separated.Form

/-!
# A nonzero leading field on the coefficient ring

Any nonzero locally nilpotent derivation preserving a nonconstant
polynomial in the free variable induces a nonzero locally nilpotent
derivation on the coefficient algebra fixing the leading coefficient.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.LND
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

variable {k T : Type*} [Field k] [CharZero k] [CommRing T] [IsDomain T] [Algebra k T]
variable {D : Derivation k T[X] T[X]} {G : T[X]} {m : ℕ}

private theorem moves_coefficients (hn : D ≠ 0) (hG : 0 < G.natDegree) (h : D G = 0) :
    ∃ t : T, D (C t) ≠ 0 := by
  by_contra! hC
  have he (P : T[X]) : D P = derivative P * D X := by
    induction P using Polynomial.induction_on with
    | C c => rw [hC, derivative_C, zero_mul]
    | add f g hf hg => rw [map_add, derivative_add, hf, hg, add_mul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, D.leibniz, derivative_mul, derivative_X, ih,
        smul_eq_mul, smul_eq_mul]
      ring
  have : HasUniqueDiv T := HasUniqueDiv.of_isTorsionFree k T
  have hX : D X = 0 := (mul_eq_zero.mp ((he G).symm.trans h)).resolve_left
    (derivative_ne_zero.mpr hG.ne')
  exact hn (Derivation.ext fun P => by rw [he, hX, mul_zero, zero_apply])

private theorem field_zero_X (hn : LocallyNilpotent D)
    (hC : ∀ t, (D (C t)).natDegree ≤ m) (hX : (D X).natDegree ≤ 1+m) :
    LocallyNilpotent (leadingField D m) ∧ leadingField D m X = 0 := by
  have h := Top.nilpotent (D := D) (E := leadingField D m) (m := m)
    (fun c => ⟨hC c, leadingField_C D m c⟩) ⟨hX, leadingField_X D m⟩ hn
  refine ⟨h, noLogDerivative _ h _ ?_⟩
  rw [leadingField_X]
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

private theorem controls_free (hn : LocallyNilpotent D) (hm : ∀ t, (D (C t)).natDegree ≤ m) :
    (D X).natDegree ≤ 1+m := by
  by_contra! h
  let r := (D X).natDegree - 1
  have h₁ : ∀ t, (D (C t)).natDegree ≤ r := fun t => (hm t).trans (by unfold r; omega)
  have he : 1+r = (D X).natDegree := by unfold r; omega
  have h₂ := (field_zero_X hn h₁ he.ge).2
  rw [leadingField_X, he, coeff_natDegree] at h₂
  have he' := C_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (pow_ne_zero _ X_ne_zero))
  rw [leadingCoeff_eq_zero.mp he', natDegree_zero] at h
  omega

/-- The same leading field annihilates the leading coefficients of every
invariant, including those of degree zero. -/
theorem leading_common [Algebra.FiniteType k T]
    (hn : LocallyNilpotent D) (hmv : ∃ t, D (C t) ≠ 0) :
    ∃ δ : Derivation k T T, LocallyNilpotent δ ∧ δ ≠ 0 ∧
      ∀ G, D G = 0 → δ G.leadingCoeff = 0 := by
  obtain ⟨m,hm,hδ⟩ := greatest D hmv
  have hx := controls_free hn hm
  obtain ⟨hE,hX⟩ := field_zero_X hn hm hx
  refine ⟨extract D m, extract_nilpotent hE hX, hδ, ?_⟩
  intro G h
  have ht : Top G.natDegree G (C G.leadingCoeff * X^G.natDegree) := ⟨le_rfl, rfl⟩
  have he := (ht.derivative (E := leadingField D m) (m := m)
    (fun c => ⟨hm c, leadingField_C D m c⟩) ⟨hx, leadingField_X D m⟩).leading
  rw [h, coeff_zero, map_zero, zero_mul, Derivation.leibniz, Derivation.leibniz_pow,
    hX, smul_zero, smul_zero, smul_zero, zero_add, smul_eq_mul, leadingField_C] at he
  have he' := (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ X_ne_zero)
  exact C_eq_zero.mp ((mul_eq_zero.mp he').resolve_right (pow_ne_zero _ X_ne_zero))

theorem leading_invariant [Algebra.FiniteType k T]
    (hn : LocallyNilpotent D) (hne : D ≠ 0) (hG : 0 < G.natDegree) (h : D G = 0) :
    ∃ δ : Derivation k T T, LocallyNilpotent δ ∧ δ ≠ 0 ∧ δ G.leadingCoeff = 0 := by
  obtain ⟨δ,hδ,he,hfix⟩ := leading_common hn (moves_coefficients hne hG h)
  exact ⟨δ,hδ,he,hfix G h⟩

theorem leading_form {a b : T} {P : T[X]} (hm : P.Monic) (hp : 0 < P.natDegree)
    (ha : a ≠ 0) : (form a b P).leadingCoeff = a := by
  rw [form, add_comm, leadingCoeff_add_of_degree_lt, leadingCoeff_mul, leadingCoeff_C,
    hm.leadingCoeff, mul_one]
  apply degree_C_lt.trans_le
  rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr ha) hm.ne_zero), natDegree_C_mul ha]
  exact_mod_cast hp

end KorasRussell.Cylinders.Separated
