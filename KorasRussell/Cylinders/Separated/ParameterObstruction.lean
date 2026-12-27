module

public import KorasRussell.Cylinders.Separated.ColumnSelection
public import KorasRussell.Cylinders.Separated.HighestCoefficient
public import KorasRussell.Cylinders.Separated.Surface
public import KorasRussell.Cylinders.Linear.ColumnComparison

/-!
# Obstruction when the two cusp generators descend through P

The divisibility argument on the coefficient surfaces works after the
polynomial change of variable, once the two large powers of the
normalization parameter are available in the parameter subalgebra.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

universe u

variable {k T N : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable [CommRing T] [IsDomain T] [UniqueFactorizationMonoid T] [Algebra k T]
variable [Algebra.FiniteType k T] [CommRing N] [IsDomain N] [UniqueFactorizationMonoid N]
variable [Algebra k N]
variable {p q : ℕ} {a b f g : T} {ρ : T[X] →ₐ[k] N} {l : N} {P : T[X]}

private theorem column_dvd (hm : P.Monic) (hp : 0 < P.natDegree) (hP : P.eval 0 = 0)
    (ha : a ≠ 0) (h : Exceptional ρ (form a b P) l)
    (ho : HasFibres k N (form a b P)) (hdet : Detects k (form a b P))
    (ht : Algebra.trdeg k T = 3) {D : Derivation k T T}
    (hn : LND.LocallyNilpotent D) (hne : D ≠ 0) (hfix : D a = 0)
    (hf : Column ρ a b l f) (hg : Column ρ a b l g) :
    coeffMap ρ f ∣ coeffMap ρ g := by
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  have : IsDomain (Surface f) := surface_domain hf.prime
  have hb : Transcendental k (reduceAt k f b) := by
    intro halg
    obtain ⟨α,hα⟩ := scalar_of_algebraic halg
    exact nonscalar ha hp hf h ho α hα.symm
  obtain ⟨E, _, hE, h₁, h₂⟩ := hf.surface_derivation ha hg.divides hn hne hfix
  have h₀ := dependence (surface_trdeg ht hf.prime) hb E hE h₁ h₂
  obtain ⟨Q,hQ⟩ := polynomial_descent hb (nonunit_levels ha hp hf h ho)
    (generic_levels hm hp hP ha hf h ho hdet) h₀
  exact image_dvd h (coeff_divides_constant h.kernel hf.divides) hf hg Q hQ

theorem excluded_parameter (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hm : P.Monic) (hpos : 0 < P.natDegree) (hP : P.eval 0 = 0) (ha : a ≠ 0)
    (h : Exceptional ρ (form a b P) l) (ho : HasFibres k N (form a b P))
    (hdet : Detects k (form a b P)) (ht : Algebra.trdeg k T = 3)
    {D : Derivation k T[X] T[X]} (hn : LND.LocallyNilpotent D)
    (hne : D ≠ 0) (hfix : D (form a b P) = 0)
    (hp' : ParamImage ρ P (l^p)) (hq' : ParamImage ρ P (l^q)) : False := by
  obtain ⟨δ,hnδ,hneδ,hδ⟩ := leading_invariant hn hne (by rwa [degree_form ha]) hfix
  rw [leading_form hm hpos ha] at hδ
  obtain ⟨f,g,hf,hg,hcop⟩ := select_columns hp hq hc ha hm hpos hP h hp' hq'
  obtain ⟨v,hv⟩ := column_dvd hm hpos hP ha h ho hdet ht hnδ hneδ hδ hf hg
  obtain ⟨w,hw⟩ := column_dvd hm hpos hP ha h ho hdet ht hnδ hneδ hδ hg hf
  have hi := coeff_injective hpos ha h.kernel
  have he : v*w = 1 := by
    apply mul_left_cancel₀ ((map_ne_zero_iff _ hi).mpr hf.prime.ne_zero)
    rw [← mul_assoc, ← hv, ← hw, mul_one]
  obtain ⟨c, hc⟩ := h.units v (IsUnit.of_mul_eq_one _ he)
  have hfg : f ∣ g := by
    refine ⟨algebraMap k T c, hi ?_⟩
    rw [map_mul, AlgHom.commutes, hc, hv]
  exact hf.prime.not_isUnit (hcop.isUnit_of_dvd hfg)

end KorasRussell.Cylinders.Separated
