module

public import Mathlib.Algebra.Module.Torsion.Field
public import KorasRussell.Derivations.Definitions

/-!
# The slice theorem

The isomorphism is evaluation at a prescribed slice. We prove injectivity by
minimal degree and surjectivity by integrating a polynomial representing the
derivative. Only the element being integrated needs a nilpotence bound.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

section
variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
variable (D : Derivation k B B)

/-- Enlarge the base of a derivation to its full ring of constants. -/
def overConstants : Derivation (constants D) B B where
  toFun := D
  map_add' := map_add D
  map_smul' c x := by
    change D ((c : B) * x) = (c : B) * D x
    rw [D.leibniz, show D (c : B) = 0 from c.property, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem on_poly (s : B) (p : Polynomial (constants D)) :
    D (aeval s p) = aeval s (derivative p) * D s :=
  (overConstants D).map_aeval p s

end

/-- Antidifferentiation over a characteristic-zero field algebra. -/
theorem derivative_surjective (k : Type*) [Field k] [CharZero k] (A : Type*)
    [CommRing A] [Algebra k A] :
    Function.Surjective (derivative (R := A)) := by
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨p', rfl⟩ := hp
    obtain ⟨q', rfl⟩ := hq
    exact ⟨p' + q', map_add _ _ _⟩
  | monomial n a =>
    have hu : IsUnit ((n+1 : ℕ) : A) := by
      have hk : IsUnit ((n+1 : ℕ) : k) :=
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      simpa only [map_natCast] using hk.map (algebraMap k A)
    obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨monomial (n+1) (a * u), ?_⟩
    rw [derivative_monomial, Nat.add_sub_cancel, mul_assoc, mul_comm u, hu, mul_one]

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]
variable {D : Derivation k B B} {s : B}

/-- Algebraic independence needs only a regular value of D s. -/
theorem localSlice_injective (hs : IsLeftRegular (D s)) :
    Function.Injective (aeval (R := ↥(constants D)) s) := by
  let : HasUniqueDiv ↥(constants D) :=
    HasUniqueDiv.of_isTorsionFree k ↥(constants D)
  rw [injective_iff_map_eq_zero]
  intro p hp
  induction p using WellFounded.induction (measure (fun f : Polynomial (constants D) => f.natDegree)).wf with
  | h p ih =>
    have hd : derivative p = 0 := by
      by_cases h : p.natDegree = 0
      · exact derivative_of_natDegree_zero h
      apply ih (derivative p) (natDegree_derivative_lt h)
      apply hs
      dsimp only
      rw [mul_zero, mul_comm, ← on_poly, hp, map_zero]
    rw [eq_C_of_derivative_eq_zero hd, aeval_C] at hp
    have hc : p.coeff 0 = 0 := Subtype.ext hp
    rw [eq_C_of_derivative_eq_zero hd, hc, map_zero]

theorem exists_polynomial (hs : D s = 1) {x : B} {n : ℕ} (hx : D^[n] x = 0) :
    ∃ p : Polynomial (constants D), aeval s p = x := by
  induction n generalizing x with
  | zero =>
    exact ⟨0, by rw [map_zero]; exact hx.symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (x := D x) (by rwa [Function.iterate_succ_apply] at hx)
    obtain ⟨q, rfl⟩ := derivative_surjective k ↥(constants D) p
    have hc : x - aeval s q ∈ constants D := by
      rw [mem_constants, map_sub, on_poly, hp, hs, mul_one, sub_self]
    refine ⟨C ⟨_, hc⟩ + q, ?_⟩
    rw [map_add, aeval_C]
    exact sub_add_cancel _ _

omit [CharZero k] in
theorem iterate_on_slice (hs : D s = 1) (p : Polynomial (constants D)) (n : ℕ) :
    D^[n] (aeval s p) = aeval s (derivative^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' derivative, ih,
      on_poly, hs, mul_one]

theorem sliceCriterion (D : Derivation k B B) (s : B) (hs : D s = 1) :
    LocallyNilpotent D ↔ Function.Bijective (aeval (R := ↥(constants D)) s) := by
  constructor
  · intro hn
    refine ⟨localSlice_injective (by rw [hs]; exact isRegular_one.left), fun x => ?_⟩
    obtain ⟨n, hx⟩ := hn x
    exact exists_polynomial hs hx
  · intro hb x
    obtain ⟨p, rfl⟩ := hb.2 x
    refine ⟨p.natDegree + 1, ?_⟩
    rw [iterate_on_slice hs, iterate_derivative_eq_zero (Nat.lt_succ_self _), map_zero]

/-- Evaluation gives an isomorphism over the entire kernel. -/
def sliceEquiv (hn : LocallyNilpotent D) (hs : D s = 1) :
    Polynomial (constants D) ≃ₐ[constants D] B :=
  AlgEquiv.ofBijective _ ((sliceCriterion D s hs).mp hn)

@[simp]
theorem sliceEquiv_apply (hn : LocallyNilpotent D) (hs : D s = 1)
    (p : Polynomial (constants D)) : sliceEquiv hn hs p = aeval s p := rfl

theorem sliceEquiv_conjugates (hn : LocallyNilpotent D) (hs : D s = 1)
    (p : Polynomial (constants D)) :
    D (sliceEquiv hn hs p) = sliceEquiv hn hs (derivative p) := by
  rw [sliceEquiv_apply, sliceEquiv_apply, on_poly, hs, mul_one]

end KorasRussell.LND
