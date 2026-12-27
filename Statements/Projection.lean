module

public import KorasRussell.CyclicCovers.Projection.Cubic

public import KorasRussell.CyclicCovers.SpecialLocus
public import KorasRussell.CyclicCovers.Splitting.FactorDefinitions
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The finite projection of a nonvertical singular locus -/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover KorasRussell.PolynomialCover.Splitting
open KorasRussell.Discriminant (residue)

namespace KorasRussell.Results

/-- Contact, §§3–5. The monic irreducible equation describes the generic
point of the projection. Its degree is the degree of the residue-field
extension. -/
theorem projectionContact :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ), 2 ≤ p → p < q → Nat.Coprime p q → 2 ≤ d →
    ∀ (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]), e (marked K p q d k) = g →
      0 < g.natDegree → ((locusIn e).comap C).map C ≠ locusIn e →
      ∃ (f : T) (h : (FibreField f)[X]), Prime f ∧
        (locusIn e).comap C = Ideal.span {f} ∧ h.Monic ∧ Irreducible h ∧
        (∀ P : T[X], P ∈ locusIn e ↔ h ∣ P.map (residue f)) ∧
        g.map (residue f) ≠ 0 ∧ h ^ p ∣ g.map (residue f) ∧
        (∀ m : ℕ, 2 ≤ m → ∀ H : (FibreField f)[X], H ^ m ≠ g.map (residue f)) ∧
        p * h.natDegree ≤ g.natDegree ∧
        (p * h.natDegree = g.natDegree → p ∣ h.natDegree) :=
  @KorasRussell.PolynomialCover.Projection.projection_contact

/-- If the marked function on the cubic family has degree three and
the distinguished locus is nonvertical, its generic projection has
degree one and the reduction has a double and a distinct simple root. -/
theorem cubicProjection :
  ∀ {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (d k : ℕ), 2 ≤ d →
    ∀ (e : Base K 2 3 d k ≃ₐ[K] T[X]) (g : T[X]), e (marked K 2 3 d k) = g →
      g.natDegree = 3 → ((locusIn e).comap C).map C ≠ locusIn e →
      ∃ (f : T) (h r : (FibreField f)[X]), Prime f ∧
        (locusIn e).comap C = Ideal.span {f} ∧ h.Monic ∧ h.natDegree = 1 ∧
        (∀ P : T[X], P ∈ locusIn e ↔ h ∣ P.map (residue f)) ∧
        r.natDegree = 1 ∧ ¬ h ∣ r ∧ g.map (residue f) = h ^ 2 * r :=
  @KorasRussell.PolynomialCover.Projection.cubic_projection

end KorasRussell.Results
