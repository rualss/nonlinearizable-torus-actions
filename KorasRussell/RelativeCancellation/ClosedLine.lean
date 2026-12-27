module

public import KorasRussell.Derivations.Slice
public import KorasRussell.RelativeCancellation.RelativeDerivative

/-!
# A factorially closed line in a polynomial algebra

A factorially closed subalgebra of relative transcendence degree one
over a factorial domain containing the rationals is generated freely by
one polynomial. The proof uses a primitive polynomial of least degree and
integration of its relative derivative.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Algebra ℚ R]
  {σ : Type*} {A : Subalgebra R (MvPolynomial σ R)} {x : MvPolynomial σ R}

theorem LeastElement.generates (hx : LeastElement A x) (hA : Algebra.trdeg R A = 1)
    (hclosed : FactorClosed A) (y : MvPolynomial σ R) (hy : y ∈ A) :
    ∃ p : Polynomial R, Polynomial.aeval x p = y := by
  induction y using WellFounded.induction
    (measure (fun f : MvPolynomial σ R => f.totalDegree)).wf with
  | h y ih =>
    by_cases h : y.totalDegree = 0
    · refine ⟨Polynomial.C (y.coeff 0), ?_⟩
      rw [Polynomial.aeval_C, ← C_eq_algebraMap, ← totalDegree_eq_zero_iff_eq_C.mp h]
    obtain ⟨z, hz, hl, hr⟩ := hx.differentiate hA hclosed hy (Nat.pos_of_ne_zero h)
    obtain ⟨p, hp⟩ := ih z hl hz
    obtain ⟨q, rfl⟩ := LND.derivative_surjective ℚ R p
    have hc : ∀ i, pderiv i (y - Polynomial.aeval x q) = 0 := by
      intro i
      rw [map_sub, hr, Derivation.map_aeval, hp, smul_eq_mul, sub_self]
    refine ⟨Polynomial.C ((y - Polynomial.aeval x q).coeff 0) + q, ?_⟩
    rw [map_add, Polynomial.aeval_C, ← C_eq_algebraMap,
      ← constant_of_partials hc, sub_add_cancel]

theorem closedLine (A : Subalgebra R (MvPolynomial σ R)) (hA : Algebra.trdeg R A = 1)
    (hclosed : ∀ x y : MvPolynomial σ R, x*y ≠ 0 → x*y ∈ A → x ∈ A ∧ y ∈ A) :
    ∃ t : A, Function.Bijective (Polynomial.aeval (R := R) t) := by
  obtain ⟨x, hx⟩ := leastElement hA hclosed
  let t : A := ⟨x, hx.mem⟩
  have he (p : Polynomial R) : A.val (Polynomial.aeval t p) = Polynomial.aeval x p :=
    Polynomial.aeval_algHom_apply A.val t p |>.symm
  refine ⟨t, fun p q h => ?_, fun y => ?_⟩
  · apply nonconstant_injective hx.pos
    rw [← he, ← he, h]
  · obtain ⟨p, hp⟩ := hx.generates hA hclosed y y.property
    exact ⟨p, Subtype.ext ((he p).trans hp)⟩

end KorasRussell.Relative
