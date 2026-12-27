module

public import KorasRussell.Cylinders.Linear.ColumnComparison
public import KorasRussell.Cylinders.Linear.SpecialFibre
public import KorasRussell.Cylinders.Linear.OrdinaryFibre
public import KorasRussell.Cylinders.MovingRank
public import KorasRussell.CyclicCovers.Coefficients
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# The marked function cannot have degree one in a free variable

No polynomiality assumption on the new coefficient algebra is needed.
All the hypotheses of the linear obstruction are verified for the
one-variable cylinder on the standard four-variable presentation.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell

universe u

namespace Cylinders.Linear

variable {k T : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable [CommRing T] [Algebra k T] {p q d : ℕ}

omit [CharZero k] [IsAlgClosed k] in
theorem finite_coefficients (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) :
    Algebra.FiniteType k T := by
  have := Algebra.FiniteType.of_surjective φ.toAlgHom φ.surjective
  let ψ := aevalTower (AlgHom.id k T) (0 : T)
  exact Algebra.FiniteType.of_surjective ψ (fun t => ⟨C t, aevalTower_C _ _ _⟩)

omit [CharZero k] [IsAlgClosed k] in
theorem coefficient_trdeg [IsDomain T] (hp : 0 < p)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) : Algebra.trdeg k T = 3 := by
  have h := φ.trdeg_eq.symm.trans (cylinder_trdeg k p q d hp)
  rw [← trdeg_add_eq k T, Polynomial.trdeg_of_isDomain] at h
  apply (Cardinal.add_nat_inj 1).mp
  rw [Nat.cast_one, h]
  norm_num

omit [CharZero k] [IsAlgClosed k] in
theorem ordinary_all (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) :
    HasFibres k (Space k) (φ (C (KR.x k p q d))) := by
  intro α hα
  have h := (ordinary_fibre p q d hα).polynomial.change φ
  rw [map_sub C, map_sub, ← Polynomial.algebraMap_apply, φ.commutes] at h
  exact ⟨_, h⟩

omit [CharZero k] [IsAlgClosed k] in
theorem invariant_translation (hq : 0 < q) (hd : 0 < d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) :
    ∃ D : Derivation k T[X] T[X], LND.LocallyNilpotent D ∧ D ≠ 0 ∧
      D (φ (C (KR.x k p q d))) = 0 := by
  have : IsDomain (KR k p q d) := Bases.base_domain hq hd
  obtain ⟨D,hn,h⟩ := Bases.pullback_lnd φ.symm (translation_nilpotent k (KR k p q d))
  refine ⟨D, hn, ?_, ?_⟩
  · intro he
    have hu := h (φ X)
    rw [he, zero_apply, map_zero, AlgEquiv.symm_apply_apply] at hu
    exact zero_ne_one (hu.trans (show translation k _ X = 1 from derivative_X))
  · apply φ.symm.injective
    rw [h _, AlgEquiv.symm_apply_apply, map_zero]
    exact derivative_C

theorem excluded_linear (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) {a b : T} (ha : a ≠ 0)
    (he : φ (C (KR.x k p q d)) = linear a b) : False := by
  let e := (MvPolynomial.uniqueAlgEquiv (KR k p q d) (Fin 1)).restrictScalars k
  obtain ⟨hdom, hfac, _, _⟩ := PolynomialCover.coefficient_properties p q d 1
    (by omega) hc (by omega) (e.trans φ)
  have := finite_coefficients φ
  have ht := coefficient_trdeg (by omega) φ
  have ho := ordinary_all φ
  obtain ⟨D, hn, hne, hfix⟩ := invariant_translation (by omega) (by omega) φ
  obtain ⟨ε, hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < q by omega)
  have hs := (special_fibre (show 0 < d by omega) hε hp hq hc).polynomial.change φ
  rw [he] at hs ho hfix
  exact linear_obstruction hs ho ha ht hn hne hfix

end Cylinders.Linear

/-- In every decomposition of the one-cylinder as a polynomial extension
in one variable, the degree of the marked function x differs from one. -/
theorem cylinderXNotLinear (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T) :
    (φ (C (KR.x k p q d))).natDegree ≠ 1 := by
  intro h
  let G := φ (C (KR.x k p q d))
  have hg : G ≠ 0 := by
    intro hz
    exact zero_ne_one ((congrArg natDegree hz).symm.trans h)
  have hdeg : G.degree = 1 := by rw [degree_eq_natDegree hg, show G.natDegree = 1 from h]; rfl
  exact Cylinders.Linear.excluded_linear hp hq hc hd φ
    (leadingCoeff_ne_zero.mpr hg) (b := G.coeff 0) (eq_X_add_C_of_degree_eq_one hdeg)

/-- For a locally nilpotent derivation with a global slice, the marked
function cannot have a nonzero invariant first derivative. -/
theorem sliceXNotLinear (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (E : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)))
    (hn : LND.LocallyNilpotent (k := k) (B := Polynomial (KR k p q d)) E)
    (w : Polynomial (KR k p q d)) (hw : E w = 1)
    (hx : E (E (C (KR.x k p q d))) = 0) : E (C (KR.x k p q d)) = 0 := by
  by_contra he
  let x := C (KR.x k p q d)
  let T := LND.constants (k := k) (B := Polynomial (KR k p q d)) E
  let a : T := ⟨E x, hx⟩
  have h : E (x - E x * w) = 0 := by
    rw [map_sub, E.leibniz, hw, show E (E x) = 0 from hx, smul_zero, add_zero,
      smul_eq_mul, mul_one, sub_self]
  let b : T := ⟨x - E x * w, h⟩
  let φ : Polynomial T ≃ₐ[T] Polynomial (KR k p q d) := LND.sliceEquiv hn hw
  let ψ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial T :=
    AlgEquiv.restrictScalars (S := T) k φ.symm
  have ha : a ≠ 0 := fun h₀ => he (congrArg Subtype.val h₀)
  apply Cylinders.Linear.excluded_linear hp hq hc hd ψ ha (b := b)
  change φ.symm x = C a * X + C b
  rw [AlgEquiv.symm_apply_eq]
  change x = Polynomial.aeval (R := T) w (C a * X + C b)
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X]
  change x = E x * w + (x - E x * w)
  ring

end KorasRussell
