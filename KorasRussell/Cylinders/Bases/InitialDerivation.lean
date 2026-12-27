module

public import KorasRussell.Cylinders.Bases.DerivationTransfer
public import Mathlib.Tactic.Choose

/-!
# An initial locally nilpotent derivation

Reduced representatives of all generator images ensure that the maximum
shift is attained by a nonzero class. The transfer argument also applies
to iterates whose chosen upper degree bound is not sharp.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.LND
open Finsupp (weight)

namespace KorasRussell.Bases

variable (k : Type*) [CommRing k] (p q d : ℕ)

/-- The four residue classes on the initial hypersurface. -/
def coord (i : Fin 4) := coneProj k p q d (X i)

variable {k p q d}

/-- A class represented by a homogeneous polynomial of the stated bidegree. -/
def HasWeight (a : Cone k p q d) (r : Weight) : Prop :=
  ∃ g : Ambient k, IsWeightedHomogeneous (weights p q d) g r ∧ coneProj k p q d g = a

theorem HasWeight.dvd {a : Cone k p q d} {r : Weight} (ha : HasWeight a r)
    (j : Fin 4) (m : ℕ) (h : ∀ i : Exponent, weight (weights p q d) i = r → m ≤ i j) :
    coord k p q d j ^ m ∣ a := by
  obtain ⟨g, hg, rfl⟩ := ha
  have hd : X j ^ m ∣ g := power_dvd_of_support _ _
    (fun i hi => h i (hg (mem_support_iff.mp hi)))
  rw [coord, ← map_pow]
  exact map_dvd _ hd

variable [IsDomain k]

theorem initial_derivation (hp : 0 < p) (D : Derivation k (KR k p q d) (KR k p q d))
    (hn : LocallyNilpotent D) (hne : ∃ a, D a ≠ 0) :
    ∃ (E : Derivation k (Cone k p q d) (Cone k p q d)) (s : Weight),
      LocallyNilpotent E ∧
      (∃ i : Fin 4, E (coord k p q d i) ≠ 0) ∧
      (∀ i n, HasWeight (E^[n] (coord k p q d i)) (weights p q d i + n • s)) ∧
      ∀ {r : Weight} {f g : Ambient k}, Leading (weights p q d) r f g →
        D (KR.proj k p q d f) = 0 → E (coneProj k p q d g) = 0 := by
  have hπ : Function.Surjective (KR.proj k p q d) := Ideal.Quotient.mkₐ_surjective _ _
  have hρ : Function.Surjective (coneProj k p q d) := Ideal.Quotient.mkₐ_surjective _ _
  choose v hv hv' using fun i : Fin 4 => original_reduced hp (D (KR.proj k p q d (X i)))
  have hD := semiconj_of_generators hv'
  have hvn : ∃ i, v i ≠ 0 := by
    obtain ⟨i, hi⟩ := nonzero_generator hπ hne
    refine ⟨i, fun h => hi ?_⟩
    rw [← hv', h, map_zero]
  obtain ⟨s, u, hu, i, hi⟩ := Leading.exists_shift (weights p q d) v hvn
  have h₀ : coneProj k p q d (mkDerivation k u (coneEquation k p q d)) = 0 := by
    apply initial_relation ((leading_equation k p q d).derivative hu)
    rw [hD _, proj_zero.mpr (dvd_refl _), map_zero]
  obtain ⟨E, hE⟩ := descend hρ (fun _ => cone_zero) h₀
  have hX (i : Fin 4) (n : ℕ) := (Leading.self
    (isWeightedHomogeneous_X k (weights p q d) i)).iterate hu n
  refine ⟨E, s, nilpotent_of_generators hρ (fun j => ?_), ⟨i, ?_⟩, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hn (KR.proj k p q d (X j))
    refine ⟨n, ?_⟩
    rw [← hE.iterate_right n _]
    apply initial_relation (hX j n)
    rwa [hD.iterate_right n _]
  · rw [coord, ← hE _, mkDerivation_X]
    apply cone_nonzero_of_reduced hi
    exact (degreeOf_lt_iff hp).mpr fun j hj =>
      (degreeOf_lt_iff hp).mp (hv i) j ((hu i).subset hj)
  · intro j n
    exact ⟨_, (hX j n).homogeneous, hE.iterate_right n _⟩
  · intro r f g hfg hf
    rw [← hE _]
    apply initial_relation (hfg.derivative hu)
    rwa [hD _]

end KorasRussell.Bases
