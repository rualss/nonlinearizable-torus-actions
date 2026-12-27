module

public import KorasRussell.Cylinders.Slopes.Chart

/-!
# Two pole tests on the five generators

The pure pole weight uses M=0 and N=1. The perturbation M=1 and
N=pq+1 makes x,z,t all strictly negative without changing the cone.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases
open Finsupp (weight)

namespace KorasRussell.Cylinders.Slopes

variable (p q d N M : ℕ)

def pole : Fin 5 → Weight :=
  ![0, toLex (-(N : ℤ),0), toLex ((d : ℤ)*N-(M : ℤ)*p*q,0),
    toLex (-(M : ℤ)*q,0), toLex (-(M : ℤ)*p,0)]

theorem pole_s : pole p q d N M 0 = 0 := rfl

theorem pole_x : pole p q d N M 1 = toLex (-(N : ℤ),0) := rfl

theorem pole_y : pole p q d N M 2 = toLex ((d : ℤ)*N-(M : ℤ)*p*q,0) := rfl

theorem pole_z : pole p q d N M 3 = toLex (-(M : ℤ)*q,0) := rfl

theorem pole_t : pole p q d N M 4 = toLex (-(M : ℤ)*p,0) := rfl

theorem pole_mul :
    d • pole p q d N M 1 + pole p q d N M 2 = p • pole p q d N M 3 := by
  apply ofLex.injective
  ext <;> simp [pole,nsmul_eq_mul]
  ring

theorem pole_power :
    q • pole p q d N M 4 = p • pole p q d N M 3 := by
  apply ofLex.injective
  ext <;> simp [pole,nsmul_eq_mul]
  ring

variable {p q d N M}

theorem pole_y_pos (hd : 2 ≤ d) (h : M*p*q < N) : 0 < pole p q d N M 2 := by
  rw [pole_y]
  apply Prod.Lex.lt_iff.mpr
  left
  rw [ofLex_toLex]
  change 0 < (d : ℤ)*N - M*p*q
  rw [sub_pos]
  exact_mod_cast h.trans_le (Nat.le_mul_of_pos_left N (by omega))

theorem pole_x_lt (d : ℕ) (h : M*p*q < N) :
    pole p q d N M 1 < p • pole p q d N M 3 := by
  apply Prod.Lex.lt_iff.mpr
  left
  simp [pole]
  have hu : (M : ℤ)*p*q < N := by exact_mod_cast h
  linarith

variable {k : Type*} [Field k]

theorem leading_cylinder (k : Type*) [Field k] (d : ℕ) (h : M*p*q < N) :
    Leading (pole p q d N M) (p • pole p q d N M 3)
      (insert k (equation k p q d)) (insert k (coneEquation k p q d)) := by
  have he := isWeightedHomogeneous_X k (pole p q d N M)
  have hc : IsWeightedHomogeneous (pole p q d N M) (insert k (coneEquation k p q d))
      (p • pole p q d N M 3) := by
    have hu := ((he 1).pow d).mul (he 2)
    have hv := (he 4).pow q
    rw [pole_mul] at hu
    rw [pole_power] at hv
    simp only [insert,coneEquation,cusp,map_add,map_mul,map_pow,rename_X]
    exact hu.add (((he 3).pow p).add hv)
  have hx := (Leading.self (he 1)).weaken (pole_x_lt d h)
  rw [equation_split,map_add,show insert k (X 0) = X 1 from rename_X _ _]
  simpa only [zero_add] using hx.add (Leading.self hc)

theorem positive_factor {G : Five k} {r : Weight}
    (hG : IsWeightedHomogeneous (pole p q d N M) G r) (hr : 0 < r) : X 2 ∣ G := by
  rw [G.as_sum]
  apply Finset.dvd_sum
  intro i hi
  rw [X_dvd_monomial]
  right
  intro hy
  have hw : weight (pole p q d N M) i ≤ 0 := by
    rw [Finsupp.weight_eq_sum]
    apply Finset.sum_nonpos
    intro j _
    by_cases hj : j = 2
    · rw [hj,hy,zero_smul]
    apply smul_nonpos_of_nonneg_of_nonpos (Nat.zero_le _)
    fin_cases j <;> simp [pole,Prod.Lex.le_iff] at hj ⊢
    · omega
    · by_cases h : M = 0 ∨ q = 0
      · exact .inr h
      · push Not at h
        exact .inl (by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2))
    · by_cases h : M = 0 ∨ p = 0
      · exact .inr h
      · push Not at h
        exact .inl (by exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2))
  exact hr.not_ge ((hG (mem_support_iff.mp hi)) ▸ hw)

end KorasRussell.Cylinders.Slopes
