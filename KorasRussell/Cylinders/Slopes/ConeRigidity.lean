module

public import KorasRussell.Cylinders.Slopes.Transfer
public import KorasRussell.Cylinders.Bases.InvariantWeights
public import KorasRussell.Cylinders.Separated.HighestCoefficient

/-!
# Rigidity over y on the initial hypersurface

No nonzero locally nilpotent derivation of the cone fixes y. After
adjoining one variable, a locally nilpotent derivation fixing y kills
all coefficients.
-/

public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases
open KorasRussell.LND

namespace KorasRussell.Cylinders.Slopes

variable {k : Type*} [Field k] {p q d : ℕ}

theorem reduced_cone (hp : 0 < p) (a : Cone k p q d) :
    ∃ f : Ambient k, degreeOf 2 f < p ∧ coneProj k p q d f = a := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {coneEquation k p q d}) a
  let L : Ambient k := -(X 0^d * X 1 + X 3^q)
  have he : (coneProj k p q d (X 2))^p = coneProj k p q d L := by
    unfold L
    rw [← map_pow,← sub_eq_zero,← map_sub,cone_zero]
    convert dvd_refl (coneEquation k p q d) using 1
    rw [coneEquation,cusp]
    ring
  exact ⟨_,reduce_degree hp cone_rhs_degree f,reduce_eq _ he f⟩

variable [CharZero k]

theorem rigid (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {D : Derivation k (Cone k p q d) (Cone k p q d)} (hn : LocallyNilpotent D)
    (hy : D (coord k p q d 1) = 0) : D = 0 := by
  by_contra hne
  have hπ : Function.Surjective (coneProj k p q d) := Ideal.Quotient.mkₐ_surjective _ _
  have hr (a : Cone k p q d) :
      ∃ f, coneProj k p q d f = a ∧ ∀ r g, Leading (weights p q d) r f g → g ≠ 0 →
        coneProj k p q d g ≠ 0 := by
    obtain ⟨f,hf,he⟩ := reduced_cone (by omega) a
    refine ⟨f,he,fun _ g hg hn => cone_nonzero_of_reduced hn ?_⟩
    exact (degreeOf_lt_iff (by omega : 0 < p)).mpr fun i hi =>
      (degreeOf_lt_iff (by omega : 0 < p)).mp hf i (hg.subset hi)
  obtain ⟨E,s,hE,hne',hw,h⟩ := transfer hπ hπ (fun _ => cone_zero) (fun _ => cone_zero)
    (Leading.self (cone_homogeneous k p q d)) cone_ne_zero hr hn hne
  exact cannot_kill_y hE hp hq hc hd hne' hw
    (h (Leading.self (isWeightedHomogeneous_X _ _ _)) hy)

theorem cylinder_rigid (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {D : Derivation k (Polynomial (Cone k p q d)) (Polynomial (Cone k p q d))}
    (hn : LocallyNilpotent (k := k) (B := Polynomial (Cone k p q d)) D) (hy : D (Polynomial.C (coord k p q d 1)) = 0) :
    ∀ a, D (Polynomial.C a) = 0 := by
  have : IsDomain (Cone k p q d) := cone_domain (by omega)
  intro a
  by_contra h
  obtain ⟨δ,hδ,hne,he⟩ := Separated.leading_common (k := k) (T := Cone k p q d) hn ⟨a,h⟩
  have hz := he _ hy
  rw [Polynomial.leadingCoeff_C] at hz
  exact hne (rigid hp hq hc hd hδ hz)

end KorasRussell.Cylinders.Slopes
