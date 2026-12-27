module

public import KorasRussell.CyclicCovers.SpecialLocusPrime
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # The reduced Jacobian locus of the special fibre -/

@[expose] public section

noncomputable section

open MvPolynomial

namespace KorasRussell.PolynomialCover

/-- On the fibre `x=0` the relation remaining after eliminating `x` is
`z^p+t^q`. The two derivatives below generate its Jacobian ideal since
the remaining variables are free. -/
def fibreJacobian (K : Type*) [CommRing K] (p q d k : ℕ) : Ideal (Base K p q d k) :=
  let g : MvPolynomial (Fin 2) K := X 0 ^ p + X 1 ^ q
  let v : Fin 2 → Base K p q d k := ![C (KR.z K p q d), C (KR.t K p q d)]
  Ideal.span {marked K p q d k, aeval v (pderiv 0 g), aeval v (pderiv 1 g)}

theorem radical_partial_ideal {R : Type*} [CommRing R] (x z t : R) {p q : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hu : IsUnit (p : R)) (hv : IsUnit (q : R))
    (hprime : (Ideal.span {x,z,t}).IsPrime) :
    (Ideal.span {x, (p : R) * z ^ (p - 1), (q : R) * t ^ (q - 1)}).radical =
      Ideal.span {x,z,t} := by
  let I := Ideal.span {x,z,t}
  let J := Ideal.span {x, (p : R) * z ^ (p - 1), (q : R) * t ^ (q - 1)}
  apply le_antisymm
  · have h : J ≤ I := by
      apply Ideal.span_le.mpr
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl | rfl
      · exact Ideal.subset_span (by simp)
      · exact I.mul_mem_left _ (I.pow_mem_of_mem (Ideal.subset_span (by simp)) _ (by omega))
      · exact I.mul_mem_left _ (I.pow_mem_of_mem (Ideal.subset_span (by simp)) _ (by omega))
    exact (Ideal.radical_mono h).trans_eq hprime.radical
  · apply Ideal.span_le.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact Ideal.le_radical (Ideal.subset_span (by simp))
    · exact ⟨p - 1, (J.unit_mul_mem_iff_mem hu).mp (Ideal.subset_span (by simp))⟩
    · exact ⟨q - 1, (J.unit_mul_mem_iff_mem hv).mp (Ideal.subset_span (by simp))⟩

/-- The distinguished ideal in the verticality theorem cuts out the
reduced Jacobian locus of the special fibre. -/
theorem fibreJacobian_radical (K : Type*) [Field K] [CharZero K] (p q d k : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 0 < d) :
    (fibreJacobian K p q d k).radical = specialLocus K p q d k := by
  have hu (m : ℕ) (hm : 0 < m) : IsUnit (m : Base K p q d k) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr
      (Nat.cast_ne_zero.mpr hm.ne' : (m : K) ≠ 0)).map (algebraMap K (Base K p q d k))
  simp [fibreJacobian, pderiv_X, smul_eq_mul]
  exact radical_partial_ideal (marked K p q d k) _ _ hp hq (hu p (by omega)) (hu q (by omega))
    (specialLocus_prime K p q d k (by omega) (by omega) hd)

end KorasRussell.PolynomialCover
