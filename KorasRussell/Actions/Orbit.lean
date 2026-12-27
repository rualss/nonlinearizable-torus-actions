module

public import KorasRussell.Actions.Dimension
public import KorasRussell.Actions.Laurent
public import Mathlib.RingTheory.Nullstellensatz

/-!
# Dimension of the closure of a complex orbit

We identify the actual vanishing ideal of the orbit with the kernel
of evaluation at the generic group element. The quotient has the
same dimension as the transcendence degree used in the definition
of complexity.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions.Action
open Torus Torus.Action MvPolynomial Laurent

variable {n m : ℕ} (A : Action n m) (p : Space n ℂ)

def orbit : Set (Space n ℂ) := Set.range fun g : GroupT m ℂ => A.act g p

abbrev OrbitRing := MvPolynomial (Fin n) ℂ ⧸ vanishingIdeal ℂ (A.orbit p)

def orbitPoint := A.act (generic m) (algebraMap ℂ (K m) ∘ p)

theorem orbit_ideal :
    vanishingIdeal ℂ (A.orbit p) = RingHom.ker (aeval (R := ℂ) (A.orbitPoint p)).toRingHom := by
  let v := A.act (universal m) (algebraMap ℂ (L m) ∘ p)
  ext F
  have H {R : Type} [CommRing R] [Algebra ℂ R] (g : GroupT m R) :
      specialize g (aeval v F) = aeval (A.act g (algebraMap ℂ R ∘ p)) F := by
    change ((specialize g).comp (aeval v)) F = _
    rw [comp_aeval]
    change aeval (specialize g ∘ v) F = _
    rw [show v = _ from rfl,A.natural,specialize_group,
      show specialize g ∘ (algebraMap ℂ (L m) ∘ p) = algebraMap ℂ R ∘ p from
        funext fun _ => (specialize g).commutes _]
  have hv := vanishing (aeval v F)
  simp only [H] at hv
  rw [mem_vanishingIdeal_iff,orbit,Set.forall_mem_range]
  exact hv

theorem orbit_dimension (h : Algebra.trdeg ℂ (A.orbitField p) = ↑(m+1)) :
    ringKrullDim (A.OrbitRing p) = ↑(m+1) := by
  unfold OrbitRing
  rw [orbit_ideal,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivRange _)]
  change ringKrullDim (aeval (R := ℂ) (A.orbitPoint p)).range = _
  rw [aeval_range]
  exact dimension_generated (Set.finite_range _) h

/-- On a nonempty principal open, the complex orbits have Krull
dimension m+1 and codimension two. -/
theorem ComplexityTwo.krull {A : Action n m} (h : A.ComplexityTwo) (hn : m+3=n) :
    ∃ F : MvPolynomial (Fin n) ℂ, (∃ p : Space n ℂ, aeval p F ≠ 0) ∧
      ∀ p : Space n ℂ, aeval p F ≠ 0 →
        ringKrullDim (A.OrbitRing p) = ↑(m+1) ∧
        ringKrullDim (A.OrbitRing p) + 2 = ringKrullDim (MvPolynomial (Fin n) ℂ) := by
  obtain ⟨F,hF,h⟩ := h
  refine ⟨F,hF,fun p hp => ?_⟩
  have he := orbit_dimension A p (h p hp).1
  refine ⟨he,?_⟩
  rw [he]
  simp
  norm_cast

end KorasRussell.Actions.Action
