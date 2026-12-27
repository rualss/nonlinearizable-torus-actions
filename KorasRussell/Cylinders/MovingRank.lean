module

public import KorasRussell.Cylinders.Bases.Coordinates
public import KorasRussell.Cylinders.Transcendence
public import KorasRussell.CyclicCovers.Intrinsic
public import KorasRussell.Derivations.CommonKernel
public import KorasRussell.Derivations.Rank
public import Mathlib.Algebra.Polynomial.Derivation

/-!
# An obstruction to common invariants on a one-variable cylinder

The second locally nilpotent derivation is arbitrary subject to moving x.
If it had two algebraically independent invariants in common with the
original translation, its restriction to the threefold ring would be a
regular multiple of a locally nilpotent derivation. Such a restriction
necessarily kills x.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell
namespace Cylinders

open LND

variable (k A : Type*) [Field k] [CharZero k] [CommRing A] [Algebra k A]

/-- Translation along a single free variable over a k-algebra A. -/
def translation : Derivation k A[X] A[X] :=
  (derivative' (R := A)).restrictScalars k

omit [CharZero k] in
theorem translation_nilpotent : LocallyNilpotent (translation k A) := by
  intro f
  exact ⟨f.natDegree + 1, iterate_derivative_eq_zero (Nat.lt_succ_self _)⟩

omit [CharZero k] in
theorem translation_ne [Nontrivial A] : translation k A ≠ 0 := by
  intro h
  have he : translation k A X = 1 := derivative_X
  rw [h, zero_apply] at he
  exact zero_ne_one he

/-- Identify the original coefficient algebra with the kernel of translation. -/
def coefficientEquiv : A ≃ₐ[k] constants (translation k A) :=
  let f := (CAlgHom (R := k) (A := A)).codRestrict (constants (translation k A))
    (fun _ => derivative_C)
  AlgEquiv.ofBijective f (by
    constructor
    · exact fun _ _ h => C_injective (congrArg Subtype.val h)
    · have : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree k A
      intro b
      exact ⟨b.val.coeff 0, Subtype.ext (eq_C_of_derivative_eq_zero b.property).symm⟩)

theorem coefficientEquiv_apply (a : A) : (coefficientEquiv k A a).val = C a := rfl

end Cylinders

open Cylinders LND

universe u

theorem movingXRank (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (E : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)))
    (hn : LocallyNilpotent (k := k) (B := Polynomial (KR k p q d)) E) (hx : E (C (KR.x k p q d)) ≠ 0) :
    let D : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)) :=      (derivative' (R := KR k p q d)).restrictScalars k
    3 ≤ bracketRank (k := k) (B := Polynomial (KR k p q d)) D E ∧
    ¬ ∃ a : Fin 2 → common (k := k) (B := Polynomial (KR k p q d)) D E, AlgebraicIndependent k a := by
  let A := KR k p q d
  let D := translation k A
  have hfac := PolynomialCover.kr_factoriality k p q d (by omega) hc (by omega)
  have : IsDomain A := hfac.1
  have : UniqueFactorizationMonoid A := hfac.2.1
  have hD : D ≠ 0 := translation_ne k A
  have hnD : LocallyNilpotent D := translation_nilpotent k A
  have hE : E ≠ 0 := by
    intro he
    exact hx (by rw [he, zero_apply])
  have hne : constants D ≠ constants E := by
    intro heq
    have h : C (KR.x k p q d) ∈ constants D := derivative_C
    rw [heq] at h
    exact hx h
  have hi : ¬ dependentBracket D E := by
    intro hb
    obtain ⟨δ, g, _, hδ, _, hres, _⟩ := (commonKernels D E hnD hn hD hE hne hb).1
    let φ := coefficientEquiv k A
    obtain ⟨U, hU, hcomm⟩ := Bases.pullback_lnd φ hδ
    have h₀ : δ (φ (KR.x k p q d)) = 0 := by
      rw [← hcomm _, kr_lnd_x k p q d hp hq hc hd U hU, map_zero]
    have hv := hres (φ (KR.x k p q d))
    rw [h₀, Subalgebra.coe_zero, mul_zero] at hv
    exact hx hv
  have hu := (dependentBracket_iff hD hE hne).not.mp hi
  exact ⟨rank_three_le (independent_three (distinct_independent hD hE hne) hu),
    (commonPair D E hnD hn hD hE hne (cylinder_trdeg k p q d (by omega))).not.mp hi⟩

end KorasRussell
