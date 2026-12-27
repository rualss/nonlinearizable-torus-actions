module

public import KorasRussell.Cylinders.Equivalence
public import KorasRussell.Cylinders.Bases.Separation

/-!
# Failure of cancellation for the family

The comparison after one stabilization preserves x. The exclusion before
stabilization applies to all isomorphisms over the ground field.
-/

public section

namespace KorasRussell

/-- Distinct modification exponents give a pair of non-isomorphic algebras
whose one-variable polynomial extensions are isomorphic over the x-axis. -/
theorem cylinderCancellationFailure (k : Type*) [Field k] [CharZero k] (p q d e : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (he : 2 ≤ e) (hne : d ≠ e) :
    (∃ φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial (KR k p q e),
      φ (Polynomial.C (KR.x k p q d)) = Polynomial.C (KR.x k p q e)) ∧
    ¬ Nonempty (KR k p q d ≃ₐ[k] KR k p q e) :=
  ⟨cylinderEquivExists k p q d e (by omega) (by omega) hd he,
    baseNotIsomorphic k p q d e hp hq hc hd he hne⟩

end KorasRussell
