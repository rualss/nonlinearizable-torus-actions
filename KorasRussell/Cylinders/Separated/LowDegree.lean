module

public import KorasRussell.Cylinders.Separated.ScalarObstruction
public import KorasRussell.CyclicCovers.Verticality

/-!
# Low degrees over the coefficient ring

Combining the trace obstruction with low degree verticality gives
a restriction on nonconstant terms with a common leading factor,
including a divisibility obstruction in degree two.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell

universe u

namespace Cylinders.Separated.Presentation

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
variable {p q d : ℕ} (M : Presentation k T p q d)

theorem locus_correspondence : locusIn M.changeMv = M.locus := by
  rw [locusIn, specialLocus, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
    Set.image_singleton]
  change Ideal.span {M.changeMv (marked k p q d 1), M.changeMv (MvPolynomial.C (KR.z k p q d)),
    M.changeMv (MvPolynomial.C (KR.t k p q d))} = _
  rw [M.changeMv_x, changeMv]
  simp only [AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply,
    MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C]
  rfl

theorem excluded_low [CharZero k] [IsAlgClosed k] {a b : T} (ha : a ≠ 0)
    {P : T[X]} (hm : P.Monic) (hp : 0 < P.natDegree) (hle : P.natDegree ≤ p)
    (hx : M.x = form a b P) : False := by
  have := M.coefficients.1
  apply M.nonvertical hm hp ha hx
  have hdeg : (M.changeMv (marked k p q d 1)).natDegree = P.natDegree := by
    rw [M.changeMv_x, hx, degree_form ha]
  rw [← M.locus_correspondence]
  exact low_degree_verticality p q d 1 M.hp M.hpq M.hc M.hd M.changeMv
    (by rwa [hdeg]) (by rwa [hdeg])

end Cylinders.Separated.Presentation

variable (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
variable [CommRing T] [Algebra k T]
variable (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)

include hp hq hc hd

/-- At low degree even a monic polynomial over T cannot give the
nonconstant part of x after multiplication by a base element. -/
theorem cylinderXNotLowMonic (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X])
    (a b : T) (ha : a ≠ 0) (P : T[X]) (hm : P.Monic) (hP : 0 < P.natDegree)
    (hle : P.natDegree ≤ min p q) : φ (C (KR.x k p q d)) ≠ C a * P + C b := by
  intro he
  obtain ⟨M,hM⟩ := Cylinders.Separated.ordered hp hq hc hd φ
  exact M.excluded_low ha (b := b) hm hP hle (hM.trans he)

/-- In particular, if x has degree two its leading coefficient cannot
divide the coefficient of degree one. -/
theorem cylinderXQuadratic (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X])
    (a b c : T) (ha : a ≠ 0)
    (he : φ (C (KR.x k p q d)) = C a * X ^ 2 + C c * X + C b) : ¬ a ∣ c := by
  rintro ⟨u,rfl⟩
  have : Nontrivial T := ⟨a,0,ha⟩
  have hlt : (C u * X).degree < (2 : WithBot ℕ) := (degree_C_mul_X_le u).trans_lt (by decide)
  have hm : (X^2 + C u * X).Monic := monic_X_pow_add hlt
  have hn : (X^2 + C u * X).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact hlt
  apply cylinderXNotLowMonic k T p q d hp hq hc hd φ a b ha _ hm
    (by rw [hn]; decide) (by rw [hn]; exact le_min hp hq)
  rw [he, map_mul, mul_add, mul_assoc]

end KorasRussell
