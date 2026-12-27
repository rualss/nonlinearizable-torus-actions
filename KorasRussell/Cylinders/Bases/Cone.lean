module

public import KorasRussell.Cylinders.Bases.PolynomialFacts

/-!
# The initial hypersurface

The two weights are taken simultaneously in lexicographic order. The
initial equation is obtained by deleting the term x. We prove that it
defines a domain and that reduction in z is valid on both hypersurfaces.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open Finsupp (weight)

namespace KorasRussell.Bases

variable (k : Type*) [CommRing k] (p q d : ℕ)

def cusp : Ambient k := X 2 ^ p + X 3 ^ q

def coneEquation : Ambient k := X 0 ^ d * X 1 + cusp k p q

abbrev Cone := Ambient k ⧸ Ideal.span {coneEquation k p q d}

def coneProj : Ambient k →ₐ[k] Cone k p q d := Ideal.Quotient.mkₐ k _

def weights : Fin 4 → Weight :=
  ![toLex (-1, 0), toLex (d, (p : ℤ)*q), toLex (0, q), toLex (0, p)]

theorem weight_monomial (i : Exponent) :
    weight (weights p q d) i =
      toLex ((i 1 : ℤ)*d - i 0, (i 1 : ℤ)*p*q + (i 2 : ℤ)*q + (i 3 : ℤ)*p) := by
  apply ofLex.injective
  rw [weight_four]
  ext <;> simp [weights, nsmul_eq_mul] <;> ring

theorem product_weight :
    d • weights p q d 0 + weights p q d 1 = p • weights p q d 2 := by
  apply ofLex.injective
  ext <;> simp [weights, nsmul_eq_mul]

theorem pure_weight : q • weights p q d 3 = p • weights p q d 2 := by
  apply ofLex.injective
  ext <;> simp [weights, nsmul_eq_mul, mul_comm]

theorem equation_split : equation k p q d = X 0 + coneEquation k p q d := by
  simp only [equation, coneEquation, cusp, add_assoc]

theorem cone_homogeneous :
    IsWeightedHomogeneous (weights p q d) (coneEquation k p q d) (p • weights p q d 2) := by
  have h := isWeightedHomogeneous_X k (weights p q d)
  have h₁ := ((h 0).pow d).mul (h 1)
  have h₂ := (h 3).pow q
  rw [product_weight] at h₁
  rw [pure_weight] at h₂
  exact h₁.add (((h 2).pow p).add h₂)

theorem leading_equation :
    Leading (weights p q d) (p • weights p q d 2)
      (equation k p q d) (coneEquation k p q d) := by
  have h : weights p q d 0 < p • weights p q d 2 := by
    apply Prod.Lex.lt_iff.mpr
    left
    simp [weights]
  have h₁ := (Leading.self (isWeightedHomogeneous_X k _ 0)).weaken h
  rw [equation_split, ← zero_add (coneEquation k p q d)]
  simpa only [zero_add] using h₁.add (Leading.self (cone_homogeneous k p q d))

variable {k p q d}

theorem proj_zero {f : Ambient k} :
    KR.proj k p q d f = 0 ↔ equation k p q d ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem cone_zero {f : Ambient k} :
    coneProj k p q d f = 0 ↔ coneEquation k p q d ∣ f :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem cone_rel :
    coneProj k p q d (X 0)^d * coneProj k p q d (X 1) +
      (coneProj k p q d (X 2)^p + coneProj k p q d (X 3)^q) = 0 := by
  have h := (cone_zero (k := k) (p := p) (q := q) (d := d)).mpr (dvd_refl _)
  simpa only [coneEquation, cusp, map_mul, map_pow, map_add] using h

theorem cusp_noY : NoY (cusp k p q) :=
  (NoY.z.pow p).add (NoY.t.pow q)

theorem cone_rhs_degree :
    degreeOf 2 (-(X 0^d * X 1 + X 3^q) : Ambient k) = 0 := by
  rw [degreeOf_neg]
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · apply (degreeOf_mul_le _ _ _).trans
    rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 4) ≠ 0),
      degreeOf_X_of_ne (by decide : (2 : Fin 4) ≠ 1)]
  · rw [degreeOf_X_pow_of_ne _ (by decide : (2 : Fin 4) ≠ 3)]

section Domain

variable [IsDomain k]

theorem cone_degree_z (hp : 0 < p) : degreeOf 2 (coneEquation k p q d) = p := by
  have h : coneEquation k p q d = X 2^p + (X 0^d * X 1 + X 3^q) := by
    rw [coneEquation, cusp, add_left_comm]
  have hz : degreeOf 2 (X 0^d * X 1 + X 3^q : Ambient k) = 0 := by
    rw [← degreeOf_neg]; exact cone_rhs_degree
  rw [h, degreeOf_add_eq_of_degreeOf_lt (by rwa [hz, degreeOf_X_self_pow]), degreeOf_X_self_pow]

theorem cone_degree_y : degreeOf 1 (coneEquation k p q d) = 1 :=
  y_linear_degree d cusp_noY

theorem original_degree_y : degreeOf 1 (equation k p q d) = 1 := by
  rw [equation_split, add_comm, degreeOf_add_eq_of_degreeOf_lt (by
    rw [cone_degree_y, degreeOf_X_of_ne (by decide : (1 : Fin 4) ≠ 0)]
    decide), cone_degree_y]

theorem cone_ne_zero : coneEquation k p q d ≠ 0 :=
  ne_zero_of_degreeOf_ne_zero (show degreeOf 1 (coneEquation k p q d) ≠ 0 by
    rw [cone_degree_y]; decide)

theorem cone_nonzero_of_reduced {f : Ambient k} (hn : f ≠ 0) (hr : degreeOf 2 f < p) :
    coneProj k p q d f ≠ 0 := by
  intro h
  apply hn
  apply zero_of_dvd_of_degree_lt (i := 2) (cone_zero.mp h)
  rwa [cone_degree_z ((Nat.zero_le _).trans_lt hr)]

theorem cone_generator_ne_zero (hp : 2 ≤ p) (i : Fin 4) :
    coneProj k p q d (X i) ≠ 0 := by
  apply cone_nonzero_of_reduced (X_ne_zero _)
  rw [degreeOf_X]
  split <;> omega

theorem initial_relation {f g : Ambient k} {r : Weight}
    (h : Leading (weights p q d) r f g) (hf : KR.proj k p q d f = 0) :
    coneProj k p q d g = 0 :=
  cone_zero.mpr ((leading_equation k p q d).dvd cone_ne_zero h (proj_zero.mp hf))

theorem original_reduced (hp : 0 < p) (a : KR k p q d) :
    ∃ f : Ambient k, degreeOf 2 f < p ∧ KR.proj k p q d f = a := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {equation k p q d}) a
  let L : Ambient k := -(X 0 + (X 0^d * X 1 + X 3^q))
  have hL : degreeOf 2 L = 0 := by
    dsimp only [L]
    rw [degreeOf_neg]
    apply Nat.eq_zero_of_le_zero
    apply (degreeOf_add_le _ _ _).trans
    apply max_le
    · rw [degreeOf_X_of_ne (by decide : (2 : Fin 4) ≠ 0)]
    · rw [← degreeOf_neg, cone_rhs_degree]
  have h : (KR.proj k p q d (X 2))^p = KR.proj k p q d L := by
    dsimp only [L]
    rw [← map_pow, ← sub_eq_zero, ← map_sub, proj_zero]
    convert dvd_refl (equation k p q d) using 1
    rw [equation]
    ring
  exact ⟨_, reduce_degree hp hL f, reduce_eq _ h f⟩

theorem cone_reduced (hp : 0 < p) {f : Ambient k} {r : Weight}
    (hf : IsWeightedHomogeneous (weights p q d) f r) :
    ∃ g : Ambient k, degreeOf 2 g < p ∧ IsWeightedHomogeneous (weights p q d) g r ∧
      coneProj k p q d g = coneProj k p q d f := by
  let L : Ambient k := -(X 0^d * X 1 + X 3^q)
  have hL : IsWeightedHomogeneous (weights p q d) L (p • weights p q d 2) := by
    have h := isWeightedHomogeneous_X k (weights p q d)
    have h₁ := ((h 0).pow d).mul (h 1)
    have h₂ := (h 3).pow q
    rw [product_weight] at h₁
    rw [pure_weight] at h₂
    exact (h₁.add h₂).neg
  have h : (coneProj k p q d (X 2))^p = coneProj k p q d L := by
    dsimp only [L]
    rw [← map_pow, ← sub_eq_zero, ← map_sub, cone_zero]
    convert dvd_refl (coneEquation k p q d) using 1
    rw [coneEquation, cusp]
    ring
  exact ⟨_, reduce_degree hp cone_rhs_degree f, reduce_homogeneous hL hf, reduce_eq _ h f⟩

end Domain

theorem cone_domain {k : Type*} [Field k] (hq : 0 < q) : IsDomain (Cone k p q d) := by
  apply (Ideal.Quotient.isDomain_iff_prime (Ideal.span {coneEquation k p q d})).mpr
  rw [Ideal.span_singleton_prime cone_ne_zero]
  apply prime_y_linear d cusp_noY
  rintro ⟨f, hf⟩
  have h := congrArg (eval (![0, 0, 1, 0] : Fin 4 → k)) hf
  simp [cusp, zero_pow hq.ne'] at h

end KorasRussell.Bases
