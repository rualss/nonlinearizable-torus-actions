module

public import KorasRussell.Cylinders.Coordinates.ParameterReduction
public import KorasRussell.CyclicCovers.Presentation
public import KorasRussell.Derivations.Plane.Dimension
public import KorasRussell.RelativeCancellation.ClosedLine

/-!
# A marked plane kernel from a three-variable polynomial subalgebra

When all invariants of an additive flow are in k[x,z,t] and x itself
is invariant, the kernel is a factorially closed line over k[x].
Its initial coordinate is prescribed in the resulting isomorphism.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.LND
open KorasRussell.PolynomialCover

namespace KorasRussell.Cylinders.Coordinates

universe u

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [IsDomain A] [Algebra k A]
variable {D : Derivation k A A} {x : A}

theorem kernel_line (ht : Algebra.trdeg k A = 3)
    (ι : Axes k →ₐ[k] A) (hi : Function.Injective ι)
    (hx : ∀ P : k[X], ι (MvPolynomial.C P) = aeval x P)
    (hD : D x = 0) (hn : LocallyNilpotent D) (hne : D ≠ 0)
    (hr : constants D ≤ ι.range) :
    ∃ e : k[X][X] ≃ₐ[k] ↥(constants D), (e (C X)).val = x := by
  let S : Subalgebra k[X] (Axes k) :=
    { ((constants D).comap ι).toSubsemiring with
      algebraMap_mem' := fun P => by
        change ι (MvPolynomial.C P) ∈ constants D
        rw [hx]
        exact parameter_mem (constants D) hD P }
  let f : S →ₐ[k] ↥(constants D) := (ι.comp (S.val.restrictScalars k)).codRestrict (constants D)
    (fun p => p.property)
  have he : Function.Bijective f := by
    constructor
    · exact fun a b h => Subtype.ext (hi (congrArg Subtype.val h))
    · intro a
      obtain ⟨p,hp⟩ := hr a.property
      change ι p = (a : A) at hp
      have hp' : p ∈ S := show ι p ∈ constants D by rw [hp]; exact a.property
      exact ⟨⟨p,hp'⟩,Subtype.ext hp⟩
  let e : S ≃ₐ[k] ↥(constants D) := AlgEquiv.ofBijective f he
  have htS : Algebra.trdeg k[X] S = 1 := by
    have : FaithfulSMul k[X] S := (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (fun a b h => MvPolynomial.C_injective _ _ (congrArg Subtype.val h))
    have hu := constants_trdeg D hn hne
    rw [ht,← AlgEquiv.trdeg_eq (A := S) e] at hu
    rw [← trdeg_add_eq k k[X], Polynomial.trdeg_of_isDomain, add_comm 1] at hu
    apply (Cardinal.add_nat_inj 2).mp
    rw [add_assoc, show (1+1 : Cardinal) = 2 by norm_num] at hu
    norm_num
    exact hu
  have hfc : Relative.FactorClosed S := by
    intro a b hab hm
    change ι (a*b) ∈ constants D at hm
    rw [map_mul] at hm
    have hz : ι a * ι b ≠ 0 := by rw [← map_mul]; exact (map_ne_zero_iff ι hi).mpr hab
    exact (factorialClosure D hn _ _ hz).mp hm
  let : Algebra ℚ k[X] := ((algebraMap k k[X]).comp (algebraMap ℚ k)).toAlgebra
  obtain ⟨t,ht'⟩ := Relative.closedLine S htS hfc
  let g : k[X][X] ≃ₐ[k[X]] S := AlgEquiv.ofBijective (aeval t) ht'
  refine ⟨(g.restrictScalars k).trans e,?_⟩
  change ι (g (C X) : Axes k) = x
  have hg : g (C X) = algebraMap k[X] S X := g.commutes _
  rw [hg]
  exact (hx X).trans (aeval_X _)

end KorasRussell.Cylinders.Coordinates
