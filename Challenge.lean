module

public import Torus.Cubic.Nonlinear
public import Torus.Example.Coordinates
public import Torus.Leading
public import Torus.Regular
public import Torus.TangentWeights
public import Torus.Cubic.Presentation

/-!
Reference statements for Lake Comparator. This file is compiled separately
from Torus.lean. Both sides carry actual proofs, so no extra axiom or
placeholder is required even in the reference module.
-/

public section
namespace Torus

theorem double_cover (e : ℕ) (he : 3 ≤ e) :
    (∃ j : B ≃ₐ[ℂ] Y e, j (MvPolynomial.X 0) = Cover.base (F e) (MvPolynomial.X 0)) ∧
    ¬ IsCoordinate (F e) ∧ ¬ Cover.Linearizable (F e) := by
  refine ⟨Double.polynomial_ring e, noncoordinate he, ?_⟩
  rw [Cover.linearizable_iff (F_nonunit e)]
  exact noncoordinate he

theorem theorem_one (n : ℕ) (hn : 4 ≤ n) :
    4+(n-4) = n ∧ 1+(n-4) = n-3 ∧
    ∃ A : ℕ → Action (n-4),
      (∀ i, (A i).Effective ∧ (A i).GenericallyFree ∧ (A i).ComplexityThree ∧
        (∃! q, (A i).Fixed q) ∧ ¬(A i).Linearizable) ∧
      ∀ i j, (A i).Conjugate (A j) → i = j := by
  obtain ⟨_,_,a,ha,hinj⟩ := main n hn
  exact ⟨by omega,by omega,a,ha,hinj⟩

/-- Cancellation fails for the explicit cubic, even though its cylinder
is naturally isomorphic to affine five-space. -/
theorem cancellation :
    Nonempty Cubic.IsoFive ∧ ¬ Nonempty Cubic.IsoFour ∧
      Nonempty (MvPolynomial (Fin 5) ℂ ≃ₐ[ℂ] Polynomial Cubic.A) ∧
      ¬ Nonempty (B ≃ₐ[ℂ] Cubic.A) :=
  ⟨Cubic.cylinder,Cubic.no_four,Cubic.polynomial_cylinder,Cubic.not_polynomial⟩

/-- Theorem 2. The indicated subtorus is the product of the last n−4 factors. -/
theorem theorem_two (n : ℕ) (hn : 5 ≤ n) :
    4+(n-4) = n ∧ 1+(n-4) = n-3 ∧
    ∃ A : Action (n-4), A.Effective ∧ A.GenericallyFree ∧ A.ComplexityThree ∧
      (∃! q, A.Fixed q) ∧ ¬ A.Linearizable ∧
      ¬ Nonempty A.TailFour ∧ Nonempty A.TailCylinder := by
  obtain ⟨c⟩ := Cubic.chart_exists (d := n-4) (by omega)
  exact ⟨by omega,by omega,Cubic.action c,Cubic.effective c,
    Cubic.generically_free c,(Cubic.generically_free c).complexity,Cubic.fixed c,Cubic.nonlinear c,
    Cubic.fixed_not_four c,Cubic.fixed_cylinder c⟩

/-- Proposition 1, for an arbitrary nonconstant branch. -/
theorem reflection_criterion (f : B) (hf : f ∉ Set.range MvPolynomial.C) :
    Cover.Linearizable f ↔ IsCoordinate f := by
  apply Cover.linearizable_iff
  intro hu
  obtain ⟨z,_,he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  exact hf ⟨z,he.symm⟩

/-- Lemma 1, with the finite binomial series specified. -/
theorem shear_lemma (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : Jet.Chart k, Jet.r^(k+1) ∣ c.φ Jet.a - Jet.a * Jet.binom k (-1/2) :=
  Jet.binomial_chart hk

/-- Lemma 2, for any finite weighted presentation with least degrees. -/
theorem leading_lemma {σ A : Type*} [Fintype σ] [CommRing A] [Algebra ℂ A]
    (w : σ → ℤ) (π : Weight.Poly σ →ₐ[ℂ] A) (hs : Function.Surjective π)
    (sep : Graded.Separated w π) (D : Diff A) (hd : LocNil D) (hne : D ≠ 0) :
    ∃ (E : Diff (Graded.Gr w π)) (h : ℤ), LocNil E ∧ E ≠ 0 ∧
      (∀ m x, Graded.Pure w π m x → Graded.Pure w π (m+h) (E x)) ∧
      ∀ m p, Weight.Below w p m → D (π p) = 0 →
        E (Graded.proj w π (Weight.piece w m p)) = 0 := by
  obtain ⟨E,h,hE,hn,hh,_,hk⟩ := Graded.leading hs sep hd hne
  exact ⟨E,h,hE,hn,hh,hk⟩

/-- Lemma 3. The range sends (x,y,z,u) to (x,y,v,w). -/
theorem kernel_lemma (e : ℕ) (he : 0 < e) (D : Diff B) (hd : LocNil D) (hn : D ≠ 0)
    (dx : D Local.x = 0) (dv : D (Local.v e) = 0) :
    ∀ q, D q = 0 → q ∈ (Local.σ e).range :=
  fun _ h => Local.kernel he hd hn dx dv h

/-- The divisibility invariant of the tangent characters. -/
theorem tangent_divisor (e d : ℕ) :
    IsGreatest (Double.divisors (Double.weights (d := d) e)) (8*e+10) :=
  Double.max_divisor e d

/-- The concrete table, including its value along y = 0. -/
theorem explicit_example :
    Jet.Example.table.length = 18 ∧
    (Jet.r^5 ∣ Jet.Example.run Jet.Example.table Jet.a -
      (Jet.a+Jet.Example.coeffs.poly)) ∧
    ∀ {R : Type} [CommRing R] [Algebra ℂ R] (p : Double 3 R), p.y = 0 →
      Double.coordinates Jet.Example.chart p =
        ⟨p.x,p.t,p.z,p.u+Jet.Example.adjust p.x p.t p.z⟩ :=
  ⟨Jet.Example.length,Jet.Example.jet,Jet.Example.at_y_zero⟩

/-- Lemma 4, the exact kernel on the initial cubic. -/
theorem cubic_kernel (E : Diff Cubic.Gr) (h : ℤ) (hd : LocNil E)
    (hn : E ≠ 0) (hh : Cubic.Homogeneous E h) :
    ∀ p, E p = 0 ↔ p ∈ Algebra.adjoin ℂ
      {Cubic.I Local.x,Cubic.I Cubic.V,Cubic.I Cubic.W,Cubic.τ} :=
  Cubic.kernel hd hn hh

/-- Existence of uniform Laurent-polynomial coordinate formulas. -/
theorem regular_action (d : ℕ) (A : Action d) :
    ∃ F : Aff d (Regular.P d), ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (g : GroupT d R) (p : Aff d R),
        A.act g p = affMap (MvPolynomial.aeval (Regular.coords g p)) F :=
  Regular.regular A

end Torus
