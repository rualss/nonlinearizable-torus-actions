module

public import KorasRussell.Deformations.Jets
public import KorasRussell.Deformations.Polarization
public import KorasRussell.Cylinders.Bases.NormalForm

/-!
# Realizing arbitrary first-order displacements of the cusp coordinates

For the z direction we use shears leaving y + a z invariant, with
increments polynomial in that linear form, x and t. The t direction
is treated by interchanging the two cusp coordinates. Polarization
gives every monomial.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

theorem jet_z (n i j l : ℕ) (a c b : k) :
    Jet n (b • ((a • X 2 + X 1)^i * (C c * X 0^j*X 3^l) : Ambient k)) 0 := by
  let W : Ambient k := b • ((a • X 2 + X 1)^i * (C c * X 0^j*X 3^l))
  apply Jet.shear (Y := -(a • W))
  intro r
  let g := shift n (r • -(a • W)) (r • W) (r • 0)
  have he : g (a • X 2 + X 1) = a • X 2 + X 1 := by
    rw [map_add,map_smul,shift_z,shift_y]
    simp only [Algebra.smul_def]
    ring
  have ht : g (X 3) = X 3 := by simp [g]
  have hw : g W = W := by
    unfold W
    rw [map_smul,map_mul,map_pow,he,map_mul,map_mul,map_pow,map_pow,shift_x,ht]
    simp
  change g (-(a • W)) = _ ∧ g W = W ∧ g 0 = 0
  exact ⟨by rw [map_neg,map_smul,hw], hw, map_zero _⟩

theorem jet_t (n i j l : ℕ) (a c b : k) :
    Jet n 0 (b • ((a • X 3 + X 1)^i * (C c * X 0^j*X 2^l) : Ambient k)) := by
  let W : Ambient k := b • ((a • X 3 + X 1)^i * (C c * X 0^j*X 2^l))
  apply Jet.shear (Y := -(a • W))
  intro r
  let g := shift n (r • -(a • W)) (r • 0) (r • W)
  have he : g (a • X 3 + X 1) = a • X 3 + X 1 := by
    rw [map_add,map_smul,shift_t,shift_y]
    simp only [Algebra.smul_def]
    ring
  have hz : g (X 2) = X 2 := by simp [g]
  have hw : g W = W := by
    unfold W
    rw [map_smul,map_mul,map_pow,he,map_mul,map_mul,map_pow,map_pow,shift_x,hz]
    simp
  change g (-(a • W)) = _ ∧ g 0 = 0 ∧ g W = W
  exact ⟨by rw [map_neg,map_smul,hw], map_zero _, hw⟩

def realizable (k : Type*) [Field k] (hn : 0 < n) (z : Bool) : Submodule k (Ambient k) where
  carrier := {P | ∀ c : k, Jet n (if z then c • P else 0) (if z then 0 else c • P)}
  zero_mem' := fun c => by simp [Jet.zero]
  add_mem' {p q} hp hq c := by
    have H := Jet.add hn (hp c) (hq c)
    cases z <;> simpa [smul_add] using H
  smul_mem' a _ hp c := by simpa only [smul_smul] using hp (c*a)

variable [CharZero k]

theorem realize_monomial (hn : 0 < n) (dir : Bool) (i : Fin 4 →₀ ℕ) (c : k) :
    monomial i c ∈ realizable k hn dir := by
  rw [Bases.monomial_four]
  cases dir
  · have H := powers_span (realizable k hn false) (X 1) (X 3)
      (C c * X 0 ^ i 0 * X 2 ^ i 2) (i 3) (i 1)
      (fun a b => jet_t n _ _ _ a c b)
    convert H using 1
    ring
  · have H := powers_span (realizable k hn true) (X 1) (X 2)
      (C c * X 0 ^ i 0 * X 3 ^ i 3) (i 2) (i 1)
      (fun a b => jet_z n _ _ _ a c b)
    convert H using 1
    ring

theorem realize (hn : 0 < n) (Z T : Ambient k) : Jet n Z T := by
  have H (P : Ambient k) (dir : Bool) : P ∈ realizable k hn dir := by
    rw [← support_sum_monomial_coeff P]
    exact Submodule.sum_mem _ (fun i _ => realize_monomial hn dir i (P.coeff i))
  have hz : Jet n ((1:k) • Z) 0 := H Z true 1
  have ht : Jet n 0 ((1:k) • T) := H T false 1
  simpa only [one_smul,zero_add,add_zero] using Jet.add hn hz ht

end KorasRussell.Deformations
