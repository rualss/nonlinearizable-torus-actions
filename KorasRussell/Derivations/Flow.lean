module

public import KorasRussell.Derivations.Slice

/-!
# Polynomial flows and factorial closure

We construct an orbit polynomial by prescribing every derivative at zero.
Integration terminates by local nilpotence. The Leibniz rule proves
multiplicativity by a second induction on nilpotence indices.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]

theorem exists_orbit {D : Derivation k B B} {n : ℕ} {x : B}
    (hx : D^[n] x = 0) :
    ∃ p : B[X], ∀ i : ℕ, eval 0 (derivative^[i] p) = D^[i] x := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    subst x
    exact ⟨0, fun i => by rw [iterate_map_zero, iterate_map_zero, eval_zero]⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (x := D x) (by rwa [Function.iterate_succ_apply] at hx)
    obtain ⟨q, rfl⟩ := derivative_surjective k B p
    refine ⟨q + C (x - eval 0 q), fun i => ?_⟩
    cases i with
    | zero => simp
    | succ i =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply D, derivative_add,
        derivative_C, add_zero, hp]

theorem jets_ext (k : Type*) [Field k] [CharZero k] [Algebra k B] {p q : B[X]}
    (h : ∀ i : ℕ, eval 0 (derivative^[i] p) = eval 0 (derivative^[i] q)) : p = q := by
  have : HasUniqueDiv B := HasUniqueDiv.of_isTorsionFree k B
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro i
  apply nsmul_right_injective (Nat.factorial_ne_zero i)
  simpa only [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add,
    Nat.descFactorial_self] using h i

theorem derivative_ext (k : Type*) [Field k] [CharZero k] [Algebra k B] {p q : B[X]}
    (h0 : eval 0 p = eval 0 q) (h1 : derivative p = derivative q) : p = q := by
  apply jets_ext k
  intro i
  cases i with
  | zero => exact h0
  | succ i => rw [Function.iterate_succ_apply, Function.iterate_succ_apply derivative _ q, h1]

variable {D : Derivation k B B}

namespace LocallyNilpotent

variable (hn : LocallyNilpotent D)

/-- The polynomial trajectory of an element. -/
def trajectory (x : B) : B[X] := (exists_orbit (hn x).choose_spec).choose

theorem eval_zero_iterate (x : B) (i : ℕ) :
    eval 0 (derivative^[i] (hn.trajectory x)) = D^[i] x :=
  (exists_orbit (hn x).choose_spec).choose_spec i

@[simp]
theorem eval_zero_trajectory (x : B) : eval 0 (hn.trajectory x) = x :=
  hn.eval_zero_iterate x 0

@[simp]
theorem derivative_trajectory (x : B) : derivative (hn.trajectory x) = hn.trajectory (D x) := by
  apply jets_ext k
  intro i
  rw [← Function.iterate_succ_apply, hn.eval_zero_iterate, hn.eval_zero_iterate,
    Function.iterate_succ_apply]

@[simp]
theorem trajectory_zero : hn.trajectory 0 = 0 := by
  apply jets_ext k
  intro i
  rw [hn.eval_zero_iterate, iterate_map_zero, iterate_map_zero, eval_zero]

theorem trajectory_constant {x : B} (hx : D x = 0) : hn.trajectory x = C x := by
  apply derivative_ext k
  · rw [hn.eval_zero_trajectory, eval_C]
  · rw [hn.derivative_trajectory, derivative_C, hx, hn.trajectory_zero]

theorem trajectory_add (x y : B) :
    hn.trajectory (x + y) = hn.trajectory x + hn.trajectory y := by
  apply jets_ext k
  intro i
  rw [hn.eval_zero_iterate, iterate_map_add, iterate_map_add, eval_add,
    hn.eval_zero_iterate, hn.eval_zero_iterate]

theorem trajectory_mul (x y : B) :
    hn.trajectory (x * y) = hn.trajectory x * hn.trajectory y := by
  obtain ⟨m, hm⟩ := hn x
  induction m generalizing x y with
  | zero =>
    change x = 0 at hm
    rw [hm, hn.trajectory_zero, zero_mul, zero_mul, hn.trajectory_zero]
  | succ m ih =>
    obtain ⟨n, hy⟩ := hn y
    induction n generalizing y with
    | zero =>
      change y = 0 at hy
      rw [hy, hn.trajectory_zero, mul_zero, mul_zero, hn.trajectory_zero]
    | succ n iy =>
      have hx' : D^[m] (D x) = 0 := by rwa [Function.iterate_succ_apply] at hm
      have hy' : D^[n] (D y) = 0 := by rwa [Function.iterate_succ_apply] at hy
      apply derivative_ext k
      · simp
      · rw [derivative_mul, hn.derivative_trajectory, hn.derivative_trajectory,
          hn.derivative_trajectory, D.leibniz, smul_eq_mul, smul_eq_mul,
          mul_comm y (D x), hn.trajectory_add, ih _ y hx', iy _ hy', add_comm]

/-- The exponential map into the polynomial algebra. -/
def flow : B →ₐ[k] B[X] where
  toFun := hn.trajectory
  map_zero' := hn.trajectory_zero
  map_one' := by rw [hn.trajectory_constant D.map_one_eq_zero, map_one]
  map_add' := hn.trajectory_add
  map_mul' := hn.trajectory_mul
  commutes' r := hn.trajectory_constant (D.map_algebraMap r)

@[simp]
theorem eval_zero_flow (x : B) : eval 0 (hn.flow x) = x := hn.eval_zero_trajectory x

@[simp]
theorem derivative_flow (x : B) : derivative (hn.flow x) = hn.flow (D x) :=
  hn.derivative_trajectory x

theorem flow_injective : Function.Injective hn.flow :=
  Function.LeftInverse.injective hn.eval_zero_flow

@[simp]
theorem flow_eq_zero {x : B} : hn.flow x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ hn.flow_injective

theorem flow_constant {x : B} (hx : D x = 0) : hn.flow x = C x := hn.trajectory_constant hx

theorem flow_coeff (x : B) (i : ℕ) :
    i.factorial • (hn.flow x).coeff i = D^[i] x := by
  change i.factorial • (hn.trajectory x).coeff i = _
  simpa only [← coeff_zero_eq_eval_zero, coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self] using hn.eval_zero_iterate x i

theorem natDegree_flow_eq_zero {x : B} : (hn.flow x).natDegree = 0 ↔ D x = 0 := by
  have : HasUniqueDiv B := HasUniqueDiv.of_isTorsionFree k B
  rw [← derivative_eq_zero, hn.derivative_flow, hn.flow_eq_zero]

/-- Evaluate the orbit at a scalar time. -/
def timeMap (t : k) : B →ₐ[k] B where
  __ := (evalRingHom (algebraMap k B t)).comp hn.flow.toRingHom
  commutes' r := by
    change eval (algebraMap k B t) (hn.flow (algebraMap k B r)) = _
    rw [hn.flow_constant (D.map_algebraMap r), eval_C]

theorem timeMap_apply (t : k) (x : B) :
    hn.timeMap t x = eval (algebraMap k B t) (hn.flow x) := rfl

theorem map_flow (t : k) (x : B) :
    (hn.flow x).map (hn.timeMap t).toRingHom =
      (hn.flow x).comp (X + C (algebraMap k B t)) := by
  obtain ⟨n, hx⟩ := hn x
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    subst x
    simp
  | succ n ih =>
    apply derivative_ext k
    · rw [← coeff_zero_eq_eval_zero, coeff_map, coeff_zero_eq_eval_zero,
        hn.eval_zero_flow, eval_comp, eval_add, eval_X, eval_C, zero_add]
      rfl
    · rw [derivative_map, derivative_comp, derivative_X_add_C, one_mul, hn.derivative_flow]
      exact ih _ (by rwa [Function.iterate_succ_apply] at hx)

theorem timeMap_add (s t : k) (x : B) :
    hn.timeMap s (hn.timeMap t x) = hn.timeMap (s + t) x := by
  change (hn.timeMap s).toRingHom (eval (algebraMap k B t) (hn.flow x)) = _
  rw [← eval₂_at_apply, eval₂_eq_eval_map, hn.map_flow, eval_comp, eval_add, eval_X, eval_C,
    show (hn.timeMap s).toRingHom (algebraMap k B t) = _ from (hn.timeMap s).commutes t,
    hn.timeMap_apply, map_add, add_comm]

@[simp]
theorem timeMap_zero (x : B) : hn.timeMap 0 x = x := by
  rw [hn.timeMap_apply, map_zero, hn.eval_zero_flow]

/-- Every scalar time acts by an algebra automorphism, inverted by the opposite time. -/
def timeEquiv (t : k) : B ≃ₐ[k] B :=
  AlgEquiv.ofAlgHom (hn.timeMap t) (hn.timeMap (-t))
    (by ext x; simp [hn.timeMap_add]) (by ext x; simp [hn.timeMap_add])

@[simp]
theorem timeEquiv_apply (t : k) (x : B) : hn.timeEquiv t x = hn.timeMap t x := rfl

end LocallyNilpotent

section Domain
variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]

/-- Both factors of a nonzero invariant product are invariant. -/
theorem factorialClosure (D : Derivation k B B) (hn : LocallyNilpotent D)
    (x y : B) (hxy : x * y ≠ 0) :
    x * y ∈ constants D ↔ x ∈ constants D ∧ y ∈ constants D := by
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  simp only [mem_constants, ← hn.natDegree_flow_eq_zero, map_mul,
    natDegree_mul (hn.flow_eq_zero.not.mpr hx) (hn.flow_eq_zero.not.mpr hy),
    Nat.add_eq_zero_iff]

/-- A logarithmic derivative lying in the ring must vanish. -/
theorem noLogDerivative (D : Derivation k B B) (hn : LocallyNilpotent D)
    (x : B) (h : x ∣ D x) : D x = 0 := by
  rw [← hn.flow_eq_zero, ← hn.derivative_flow, ← dvd_derivative_iff, hn.derivative_flow]
  exact map_dvd _ h

end Domain
end KorasRussell.LND
