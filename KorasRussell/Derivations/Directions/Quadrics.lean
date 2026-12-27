module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import KorasRussell.Derivations.Directions.BaseChange

/-!
# Quadratic generators and functorial interpretation

Every coefficient in the definition of the direction ideal is a homogeneous
quadric. Its zeros after arbitrary base change give exactly the specialized
minor equations, including on nonreduced test rings.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.LND.Directions

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Homogeneity in the direction coordinates of a nested polynomial. -/
def Homogeneous (p : Space (Space R)) (n : ℕ) : Prop :=
  ∀ m, IsHomogeneous (p.coeff m) n

namespace Homogeneous

variable {p q : Space (Space R)} {a b : ℕ}

theorem add (hp : Homogeneous p a) (hq : Homogeneous q a) :
    Homogeneous (p + q) a := by
  intro m
  simpa using (hp m).add (hq m)

theorem sub (hp : Homogeneous p a) (hq : Homogeneous q a) :
    Homogeneous (p - q) a := by
  intro m
  simpa using (hp m).sub (hq m)

theorem neg (hp : Homogeneous p a) : Homogeneous (-p) a := by
  intro m
  simpa using (hp m).neg

theorem mul (hp : Homogeneous p a) (hq : Homogeneous q b) :
    Homogeneous (p * q) (a+b) := by
  classical
  intro m
  rw [MvPolynomial.coeff_mul]
  generalize Finset.antidiagonal m = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isHomogeneous_zero _ _ _
  | @insert t s ht ih =>
    rw [Finset.sum_insert ht]
    exact ((hp t.1).mul (hq t.2)).add ih

theorem base (p : Space R) : Homogeneous (MvPolynomial.map C p) 0 := by
  intro m
  rw [MvPolynomial.coeff_map]
  exact isHomogeneous_C _ _

theorem linear (R : Type*) [CommRing R] (i : Fin 4) :
    Homogeneous (C (X i : Space R)) 1 := by
  classical
  intro m
  rw [MvPolynomial.coeff_C]
  split
  · exact isHomogeneous_X _ _
  · exact isHomogeneous_zero _ _ _

theorem directional (p : Space R) :
    Homogeneous (direction X (MvPolynomial.map C p)) 1 := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, derivation_C]
    intro m
    simpa using isHomogeneous_zero (σ := Fin 4) (R := R) 1
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul, map_X, Derivation.leibniz, direction_X, smul_eq_mul, smul_eq_mul]
    have hx : Homogeneous (X i : Space (Space R)) 0 := by
      simpa only [map_X] using base (X i : Space R)
    exact ((base p).mul (linear R i)).add (hx.mul hp)

end Homogeneous

theorem directionQuadrics (D : VectorField R) (i j l : Fin 4) (m : Fin 4 →₀ ℕ) :
    IsHomogeneous ((minor (change (C : R →+* Space R) D) (direction X) i j l).coeff m) 2 := by
  let V := change (C : R →+* Space R) D
  let E := direction (X : Fin 4 → Space R)
  have hv (r : Fin 4) : Homogeneous (V (X r)) 0 := by
    rw [show V = change C D from rfl, change_X]
    exact Homogeneous.base _
  have he (r : Fin 4) : Homogeneous (E (X r)) 1 := by
    rw [show E = direction X from rfl, direction_X]
    exact Homogeneous.linear _ _
  have hl (r : Fin 4) : Homogeneous (⁅V, E⁆ (X r)) 1 := by
    rw [Derivation.commutator_apply, show E = direction X from rfl,
      direction_X, derivation_C, zero_sub, show V = change C D from rfl, change_X]
    exact (Homogeneous.directional _).neg
  have term (a b c : Fin 4) :
      Homogeneous (V (X a) * E (X b) * ⁅V,E⁆ (X c)) 2 :=
    ((hv a).mul (he b)).mul (hl c)
  rw [minor, Matrix.det_fin_three]
  exact (((((term i j l).sub (term i l j)).sub (term j i l)).add (term j l i)).add
    (term l i j)).sub (term l j i) m

theorem directionTest (D : VectorField R) (f : R →+* S) (v : Fin 4 → S) :
    equations D ≤ RingHom.ker (eval₂Hom f v) ↔
      ∀ i j l, minor (change f D) (direction v) i j l = 0 := by
  let ψ := eval₂Hom f v
  have hc : ψ.comp C = f := RingHom.ext fun r => eval₂Hom_C _ _ _
  have hx : ψ ∘ X = v := by
    funext i
    exact eval₂_X _ _ _
  have he (i j l : Fin 4) :
      MvPolynomial.map ψ (minor (change (C : R →+* Space R) D) (direction X) i j l) =
        minor (change f D) (direction v) i j l := by
    rw [map_minor, change_comp, change_direction, hc, hx]
  rw [equations, Ideal.span_le]
  constructor
  · intro h i j l
    rw [← he]
    apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_map]
    exact RingHom.mem_ker.mp (h ⟨i, j, l, m, rfl⟩)
  · intro h p hp
    obtain ⟨i,j,l,m,rfl⟩ := hp
    apply RingHom.mem_ker.mpr
    rw [← MvPolynomial.coeff_map, show eval₂Hom f v = ψ from rfl, he, h]
    rfl

end KorasRussell.LND.Directions
