module

public import KorasRussell.CyclicCovers.Pullback

/-! # The distinguished closed subscheme of the special fibre -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

/-- The locus `x=z=t=0` on the cylinder. For the singular cusp it is the
reduced singular locus of the fibre `x=0`. -/
def specialLocus (K : Type*) [CommRing K] (p q d k : ℕ) : Ideal (Base K p q d k) :=
  Ideal.span {marked K p q d k, MvPolynomial.C (KR.z K p q d), MvPolynomial.C (KR.t K p q d)}

/-- The ideal of the distinguished locus in a polynomial decomposition. -/
def locusIn {K T : Type*} [CommRing K] [CommRing T] [Algebra K T] {p q d k : ℕ}
    (e : Base K p q d k ≃ₐ[K] T[X]) : Ideal T[X] :=
  (specialLocus K p q d k).map e.toRingEquiv.toRingHom

end KorasRussell.PolynomialCover
