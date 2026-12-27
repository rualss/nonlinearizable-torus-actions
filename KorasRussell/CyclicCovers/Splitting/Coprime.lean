module

public import KorasRussell.CyclicCovers.Coefficients
public import KorasRussell.CyclicCovers.Splitting.Fibre

/-!
# Non-splitting for coprime degrees

All vertical prime divisors stay prime after the polynomial cover when
the degrees of the marked coordinate and the covering polynomial are
coprime. This proof works in arbitrary characteristic.
-/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover.Splitting

variable {K T : Type*} [Field K] [IsAlgClosed K] [CommRing T] [Algebra K T]

omit [IsAlgClosed K] in
theorem pullback_relation (Q : K[X]) (g : T[X]) :
    Q.map (algebraMap K T[X]) - C g = relation (Q.map (algebraMap K T)) g := by
  rw [relation, Polynomial.map_map]
  rfl

omit [IsAlgClosed K] in
theorem scalar_fibre_iff [IsDomain T] (g : T[X]) (Q : K[X]) (hQ : 0 < Q.natDegree)
    {f : T} (hf : Prime f) :
    Prime (algebraMap T (Pullback Q g) f) ↔ Prime (fibreEquation Q g f) := by
  have hdeg : 0 < (Q.map (algebraMap K T)).natDegree := by rwa [natDegree_map]
  have hu : IsUnit (Q.map (algebraMap K T)).leadingCoeff := by
    rw [leadingCoeff_map_of_injective (algebraMap K T).injective]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ))).map _
  unfold Pullback
  rw [pullback_relation, scalar_prime_iff_generic _ _ hdeg hu hf, Polynomial.map_map]
  rfl

/-- All vertical fibres stay integral over their function fields when
the two polynomial degrees are coprime. No assumption on the roots of
the covering polynomial is needed. -/
theorem coprime_nonsplitting (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (Q : K[X])
    (he : e (marked K p q d k) = g) (hg : 0 < g.natDegree) (hQ : 0 < Q.natDegree)
    (hcop : Nat.Coprime g.natDegree Q.natDegree) (f : T) (hf : Prime f) :
    Prime (algebraMap T (Pullback Q g) f) ∧ Irreducible (fibreEquation Q g f) := by
  obtain ⟨hdom, hfac, _⟩ := coefficient_properties p q d k hp hc hd e
  have h := (pullback_of_equiv p q d k e he Q hp hc hd (ne_zero_of_natDegree_gt hQ)).2.1
  have hdeg : (Q.map (algebraMap K T)).natDegree = Q.natDegree := natDegree_map _
  have hu : IsUnit (Q.map (algebraMap K T)).leadingCoeff := by
    rw [leadingCoeff_map_of_injective (algebraMap K T).injective]
    exact (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hQ))).map _
  have hpr : Prime (algebraMap T (Pullback Q g) f) := by
    unfold Pullback at h ⊢
    rw [pullback_relation] at h ⊢
    exact scalar_prime (by rwa [hdeg]) hu hg (by rwa [hdeg]) hf
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  exact ⟨hpr, ((scalar_fibre_iff g Q hQ hf).mp hpr).irreducible⟩

end KorasRussell.PolynomialCover.Splitting
