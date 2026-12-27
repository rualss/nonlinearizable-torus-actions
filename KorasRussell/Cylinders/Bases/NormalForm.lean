module

public import KorasRussell.Cylinders.Bases.Leading
public import KorasRussell.Basic.Regular
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Tactic.Ring

/-!
# Reduction in the z-coordinate

Reduction of z-powers modulo a monic relation of degree p is simultaneous
for the original hypersurface and the associated homogeneous hypersurface.
For a homogeneous right-hand side this preserves the specified bidegree.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open Finsupp (weight)

namespace KorasRussell.Bases

abbrev Ambient (k : Type*) [CommRing k] := MvPolynomial (Fin 4) k
abbrev Exponent := Fin 4 →₀ ℕ

variable {k : Type*} [CommRing k]

theorem monomial_four (i : Exponent) (c : k) :
    monomial i c = C c * (X 0 ^ i 0 * X 1 ^ i 1 * X 2 ^ i 2 * X 3 ^ i 3) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_four]

theorem weight_four (w : Fin 4 → Weight) (i : Exponent) :
    weight w i = i 0 • w 0 + i 1 • w 1 + i 2 • w 2 + i 3 • w 3 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_four]

theorem power_dvd_of_support {f : Ambient k} (a : Fin 4) (m : ℕ)
    (h : ∀ i ∈ f.support, m ≤ i a) : X a ^ m ∣ f := by
  rw [f.as_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  apply dvd_mul_of_dvd_right
  exact (pow_dvd_pow _ (h i hi)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))

variable (p : ℕ) (L : Ambient k)

/-- Replace z to the power p by the polynomial L. -/
def reduceTerm (i : Exponent) (c : k) : Ambient k :=
  C c * (X 0 ^ i 0 * X 1 ^ i 1 * (L ^ (i 2 / p) * X 2 ^ (i 2 % p)) * X 3 ^ i 3)

/-- Reduction applied to every term. -/
def reduce (f : Ambient k) : Ambient k :=
  ∑ i ∈ f.support, reduceTerm p L i (f.coeff i)

variable {p L}

theorem reduce_eq {T : Type*} [CommRing T] [Algebra k T] (π : Ambient k →ₐ[k] T)
    (hL : (π (X 2))^p = π L) (f : Ambient k) : π (reduce p L f) = π f := by
  calc
    π (reduce p L f) = ∑ i ∈ f.support, π (monomial i (f.coeff i)) := by
      rw [reduce, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [reduceTerm, monomial_four, map_mul, map_pow, ← hL, ← pow_mul,
        ← pow_add, Nat.div_add_mod]
    _ = _ := by rw [← map_sum, support_sum_monomial_coeff]

theorem reduce_degree [Nontrivial k] (hp : 0 < p) (hL : degreeOf 2 L = 0)
    (f : Ambient k) : degreeOf 2 (reduce p L f) < p := by
  rw [reduce]
  apply Finset.sum_induction _ (fun g : Ambient k => degreeOf 2 g < p)
  · intro a b ha hb
    exact (degreeOf_add_le 2 a b).trans_lt (max_lt ha hb)
  · simpa only [degreeOf_zero] using hp
  intro i _
  have h₀ : degreeOf 2 (X 0 ^ i 0 * X 1 ^ i 1 : Ambient k) = 0 := by
    apply le_antisymm _ (Nat.zero_le _)
    apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 4) ≠ 0),
      degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 4) ≠ 1)]
  have h₁ : degreeOf 2 (L ^ (i 2 / p)) = 0 := by
    exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [hL, mul_zero]))
  have h₂ : degreeOf 2 (L ^ (i 2 / p) * X 2 ^ (i 2 % p)) < p := by
    apply (degreeOf_mul_le _ _ _).trans_lt
    rw [h₁, degreeOf_X_self_pow, zero_add]
    exact Nat.mod_lt _ hp
  rw [reduceTerm]
  apply (degreeOf_C_mul_le _ _ _).trans_lt
  apply (degreeOf_mul_le _ _ _).trans_lt
  rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 4) ≠ 3), add_zero]
  apply (degreeOf_mul_le _ _ _).trans_lt
  rwa [h₀, zero_add]

theorem reduce_homogeneous {w : Fin 4 → Weight} {r : Weight} {f : Ambient k}
    (hL : IsWeightedHomogeneous w L (p • w 2)) (hf : IsWeightedHomogeneous w f r) :
    IsWeightedHomogeneous w (reduce p L f) r := by
  apply IsWeightedHomogeneous.sum
  intro i hi
  have hw := hf (mem_support_iff.mp hi)
  rw [weight_four] at hw
  have Xh := isWeightedHomogeneous_X k w
  have h := ((((Xh 0).pow (i 0)).mul ((Xh 1).pow (i 1))).mul
    ((hL.pow (i 2 / p)).mul ((Xh 2).pow (i 2 % p)))).mul ((Xh 3).pow (i 3))
  rw [← mul_nsmul, ← add_nsmul, Nat.div_add_mod, hw] at h
  exact h.C_mul _

end KorasRussell.Bases
