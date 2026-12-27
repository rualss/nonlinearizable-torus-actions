module

public import KorasRussell.Discriminant.NormDegree

/-! # A minimal nonconstant polynomial solution of a constant norm equation -/

@[expose] public section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] [IsDomain T] {P : T[X]} {U : Double P}

/-- A prime norm forces irreducibility upstairs. -/
theorem irreducible_of_prime_norm (h : Prime U.norm) : Irreducible U := by
  refine ⟨fun hu ↦ h.not_isUnit (hu.map QuadraticAlgebra.norm), ?_⟩
  intro V W he
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, QuadraticAlgebra.isUnit_iff_norm_isUnit]
  exact h.irreducible.isUnit_or_isUnit (by rw [he, map_mul])

omit [IsDomain T] in
theorem exists_minimal (hu : U.im ≠ 0) (hn : U.norm.natDegree = 0) :
    ∃ V : Double P, V.im ≠ 0 ∧ V.norm.natDegree = 0 ∧
      ∀ Z : Double P, Z.im ≠ 0 → Z.norm.natDegree = 0 → V.im.natDegree ≤ Z.im.natDegree := by
  classical
  have hex : ∃ n : ℕ, ∃ V : Double P,
      V.im ≠ 0 ∧ V.norm.natDegree = 0 ∧ V.im.natDegree = n := ⟨_, U, hu, hn, rfl⟩
  obtain ⟨V, hv, hv', hV⟩ := Nat.find_spec hex
  refine ⟨V, hv, hv', fun Z hz hz' ↦ ?_⟩
  rw [hV]
  exact Nat.find_min' hex ⟨Z, hz, hz', rfl⟩

variable [CharZero T]

/-- A nonzero quadratic coefficient precludes equality with the conjugate. -/
theorem ne_star (hu : U.im ≠ 0) : U ≠ star U := by
  intro h
  have hh := congrArg QuadraticAlgebra.im h
  rw [QuadraticAlgebra.im_star] at hh
  exact mul_ne_zero two_ne_zero hu (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hh)

theorem not_dvd_star_of_prime_norm (hp : 0 < P.natDegree) (h : Prime U.norm)
    (hn : U.norm.natDegree = 0) (hunit : ∀ a : Double P, IsUnit a → a.im = 0) :
    ¬ U ∣ star U := by
  rintro ⟨V, hV⟩
  have hu := im_ne_zero_of_prime_norm h
  have hr := ne_zero_of_natDegree_gt (norm_re_pos hp hu hn)
  have he := congrArg QuadraticAlgebra.norm hV
  rw [QuadraticAlgebra.norm_star, map_mul] at he
  have hv : V.norm = 1 := mul_left_cancel₀ h.ne_zero (by rw [← he, mul_one])
  have hi := hunit V (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hv ▸ isUnit_one))
  have hre := congrArg QuadraticAlgebra.re hV
  rw [QuadraticAlgebra.re_star, QuadraticAlgebra.re_mul, hi, mul_zero, add_zero, zero_mul,
    add_zero] at hre
  have h1 : V.re = 1 := mul_left_cancel₀ hr (by rw [← hre, mul_one])
  have hv1 : V = 1 := QuadraticAlgebra.ext h1 hi
  rw [hv1, mul_one] at hV
  exact ne_star hu hV.symm

end KorasRussell.Discriminant
