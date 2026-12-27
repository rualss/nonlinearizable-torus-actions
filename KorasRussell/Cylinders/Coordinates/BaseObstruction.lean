module

public import KorasRussell.Cylinders.Coordinates.Leading
public import KorasRussell.Cylinders.Coordinates.KernelResidue
public import KorasRussell.Cylinders.Coordinates.Origin
public import KorasRussell.Cylinders.Coordinates.Specialization

/-!
# No element of the original threefold is a coordinate of the cylinder

The argument uses the marked plane kernel of a leading derivation and
two points of a single normalized exceptional level. It only needs
factoriality of the resulting base surface, which follows from the
polynomiality of its cylinder.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.LND
open KorasRussell.Cylinders.Coordinates
open KorasRussell.Cylinders.Linear

namespace KorasRussell

universe u

/-- No element of the base ring can be one of four polynomial coordinates
of the one-variable cylinder. -/
theorem baseNotCoordinate (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (f : KR k p q d) :
    ¬ ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] MvPolynomial (Fin 4) k,
      φ (C f) = MvPolynomial.X 0 := by
  rintro ⟨φ,hφ⟩
  have hp' : 0 < p := by omega
  have hd' : 0 < d := by omega
  obtain ⟨hDom,_,_,hp₀⟩ := PolynomialCover.kr_factoriality k p q d hp' hc hd'
  have hx := hp₀ 0
  rw [map_zero,sub_zero] at hx
  let ψ := φ.trans (MvPolynomial.finSuccEquiv k 3)
  have he : ψ (C f) = X := by
    unfold ψ; rw [AlgEquiv.trans_apply,hφ,MvPolynomial.finSuccEquiv_X_zero]
  have h₀ := nonscalar hp hq hd ψ he
  obtain ⟨D,hne,hn,hf⟩ := coordinateLeading k _ φ _ hφ
  rw [leadingCoeff_C] at hf
  obtain ⟨e,he'⟩ := kernelAxis k p q d hp hq hc hd D hn hne
  have hm := marked_pair (constants D) e he'
  let u := (e X).val
  have hu : D u = 0 := (e X).property
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < q by omega)
  have hs := special_fibre hd' hε hp hq hc
  obtain ⟨U,hU⟩ := cusp_polynomial hd' hε (Bases.invariant_of_nonzero hp hq hc hd hne hn hu).mem_adjoin
  have hu₂ := cusp_degree hs hU (hm hf) h₀
  apply obstruction he hx h₀ hne hn (kr_lnd_x k p q d hp hq hc hd D hn) hf hm hs hU hu₂
  intro a
  exact ⟨MvPolynomial.aeval ![a,(0 : k)],MvPolynomial.aeval_X _ _⟩

end KorasRussell
