module

public import KorasRussell.CyclicCovers.SpecialLocus
public import Mathlib.RingTheory.Polynomial.Basic

/-! # The coordinate ring of the distinguished locus -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable (K : Type*) [CommRing K] (p q d k : ℕ)

/-- Erase the three vanishing coordinates and retain `y`. -/
def projectLine (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    KR K p q d →ₐ[K] K[X] :=
  KR.lift K p q d 0 X 0 0 (by simp [zero_pow hp.ne', zero_pow hq.ne', zero_pow hd.ne'])

theorem ker_projectLine (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    RingHom.ker (projectLine K p q d hp hq hd).toRingHom =
      Ideal.span {KR.x K p q d, KR.z K p q d, KR.t K p q d} := by
  let I := Ideal.span {KR.x K p q d, KR.z K p q d, KR.t K p q d}
  let π := Ideal.Quotient.mkₐ K I
  let φ := projectLine K p q d hp hq hd
  have hx : π (KR.x K p q d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hz : π (KR.z K p q d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have ht : π (KR.t K p q d) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have he : (aeval (π (KR.y K p q d))).comp φ = π := by
    refine KR.hom_ext (k := K) (p := p) (q := q) (d := d) (R := KR K p q d ⧸ I)
      (f := (aeval (π (KR.y K p q d))).comp φ) (g := π) ?_ ?_ ?_ ?_ <;> simp [φ, projectLine, hx, hz, ht]
  apply le_antisymm
  · intro a ha
    have h : φ a = 0 := ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π a = 0
    rw [← he, AlgHom.comp_apply, h, map_zero]
  · rw [Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl <;>
      simp [RingHom.mem_ker, projectLine]

theorem specialLocus_ker (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    specialLocus K p q d k =
      RingHom.ker (MvPolynomial.map (σ := Fin k) (projectLine K p q d hp hq hd).toRingHom) := by
  rw [MvPolynomial.ker_map, ker_projectLine, Ideal.map_span]
  simp only [specialLocus, marked, Set.image_insert_eq, Set.image_singleton]

theorem specialLocus_prime [IsDomain K] (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    (specialLocus K p q d k).IsPrime := by
  rw [specialLocus_ker K p q d k hp hq hd]
  exact RingHom.ker_isPrime _

abbrev QuotientRing {R : Type*} [CommRing R] (I : Ideal R) := R ⧸ I

/-- The locus has coordinates `y` and the free variables. -/
def specialLocusEquiv (hp : 0 < p) (hq : 0 < q) (hd : 0 < d) :
    QuotientRing (R := Base K p q d k) (specialLocus K p q d k) ≃+* MvPolynomial (Fin k) K[X] := by
  rw [specialLocus_ker K p q d k hp hq hd]
  apply RingHom.quotientKerEquivOfSurjective
  apply MvPolynomial.map_surjective
  intro f
  refine ⟨aeval (KR.y K p q d) f, ?_⟩
  change projectLine K p q d hp hq hd (aeval (KR.y K p q d) f) = f
  rw [← aeval_algHom_apply, projectLine, KR.lift_y]
  simp

end KorasRussell.PolynomialCover
