module

public import KorasRussell.Basic.CoordinateRing
public import KorasRussell.CyclicCovers.Presentation

/-!
# Monogenic base change along a marked function

For a `K`-algebra `B`, an element `x` of `B`, and `Q ∈ K[u]`, this is the
principal quotient `B[u]/(Q(u) - x)`. This presentation is convenient when
working with a second polynomial decomposition of `B`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]

/-- The extension of a Koras–Russell ring by `k` polynomial variables. -/
abbrev Base (K : Type*) [CommRing K] (p q d k : ℕ) :=
  MvPolynomial (Fin k) (KR K p q d)

/-- The marked function on the cylinder. -/
def marked (K : Type*) [CommRing K] (p q d k : ℕ) : Base K p q d k :=
  MvPolynomial.C (KR.x K p q d)

/-- Base change along `Q(u)=x`, as a principal quotient of `B[u]`. -/
abbrev Pullback (Q : K[X]) (x : B) :=
  AdjoinRoot (Q.map (algebraMap K B) - C x)

namespace Pullback

/-- The natural map from the original ring to the pullback. -/
def base (Q : K[X]) (x : B) : B →ₐ[K] Pullback Q x :=
  AdjoinRoot.ofAlgHom K _

/-- The parameter of the pullback. -/
def parameter (Q : K[X]) (x : B) : Pullback Q x :=
  AdjoinRoot.root _

end Pullback

end KorasRussell.PolynomialCover
