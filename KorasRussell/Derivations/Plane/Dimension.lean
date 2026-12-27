module

public import KorasRussell.Derivations.Restriction

/-!
# Codimension one for the invariant algebra

A local slice supplies a singleton relative transcendence basis over the
kernel. The argument works over a domain containing the rationals.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

universe u

theorem relative_trdeg {k : Type*} {B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B]
    [Algebra k B] (D : Derivation k B B) (hn : LocallyNilpotent D) (hne : D ≠ 0) :
    Algebra.trdeg (constants D) B = 1 := by
  obtain ⟨s,hs,hc⟩ := exists_localSlice hn hne
  let A := constants D
  let C := Algebra.adjoin A ({s} : Set B)
  have he {x : B} (hx : x ∈ C) : IsAlgebraic C x :=
    isAlgebraic_algebraMap (A := B) (⟨x,hx⟩ : C)
  have h : Algebra.IsAlgebraic C B := by
    constructor
    intro x
    obtain ⟨n,hx⟩ := hn x
    obtain ⟨p,hp⟩ := clearSlice hc hx
    have hh : D s ∈ C := C.algebraMap_mem (⟨D s,hc⟩ : A)
    apply IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs)) (he (C.pow_mem hh n))
    rw [← hp]
    exact he (aeval_mem_adjoin_singleton _ _)
  apply le_antisymm
  · have := h
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk A ({s} : Set B)
  · have hi : AlgebraicIndependent A (fun _ : PUnit.{u+1} => s) :=
      algebraicIndependent_unique_type_iff.mpr (transcendental_iff_injective.mpr
        (localSlice_injective (IsRegular.of_ne_zero hs).1))
    simpa using hi.cardinalMk_le_trdeg

theorem constants_trdeg {R B : Type u} [CommRing R] [IsDomain R] [Algebra ℚ R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B]
    (D : Derivation R B B) (hn : LocallyNilpotent D) (hne : D ≠ 0) :
    Algebra.trdeg R (constants D) + 1 = Algebra.trdeg R B := by
  let : Algebra ℚ B := ((algebraMap R B).comp (algebraMap ℚ R)).toAlgebra
  have hh : D.restrictScalars ℚ ≠ 0 :=
    fun h => hne (Derivation.ext (fun x => Derivation.congr_fun h x))
  have ht : Algebra.trdeg (constants D) B = 1 := relative_trdeg (D.restrictScalars ℚ) hn hh
  rw [← ht,trdeg_add_eq]

end KorasRussell.LND
