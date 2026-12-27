module

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.Ring

/-!
# Norms for a monic polynomial relation

We use the polynomial resultant at the actual degrees. Monicity removes
the degree correction when coefficients specialize or a representative
of a residue class changes.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Resultant with a monic first argument, with degree bounds implicit. -/
def res (P F : R[X]) : R := resultant P F

variable {P F G : R[X]}

theorem res_degree (hP : P.Monic) (F : R[X]) {n : ℕ} (h : F.natDegree ≤ n) :
    resultant P F P.natDegree n = res P F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl, hP.coeff_natDegree, one_pow, one_mul]
  rfl

theorem map_res [Nontrivial S] (hP : P.Monic) (φ : R →+* S) (F : R[X]) :
    φ (res P F) = res (P.map φ) (F.map φ) := by
  unfold res
  rw [← resultant_map_map, ← hP.natDegree_map φ,
    res_degree (hP.map φ) _ natDegree_map_le]
  rfl

theorem res_mul (hP : P.Monic) (F G : R[X]) :
    res P (F*G) = res P F * res P G := by
  rw [← res_degree hP _ natDegree_mul_le, resultant_mul_right _ _ _ _ le_rfl]
  rfl

theorem res_C (hP : P.Monic) (r : R) : res P (C r) = r^P.natDegree := by
  rw [res, resultant_C_right, hP.coeff_natDegree, one_pow, one_mul]

theorem res_one (hP : P.Monic) : res P 1 = 1 := by rw [← C_1, res_C hP, one_pow]

theorem res_congr (hP : P.Monic) (h : P ∣ F-G) : res P F = res P G := by
  obtain ⟨U, hU⟩ := h
  let n := F.natDegree + G.natDegree + U.natDegree + P.natDegree
  rw [← res_degree hP F (n := n) (by unfold n; omega),
    ← res_degree hP G (n := n) (by unfold n; omega)]
  have he : F = G + P*U := sub_eq_iff_eq_add'.mp hU
  rw [he]
  exact resultant_add_mul_right _ _ _ _ _ (by unfold n; omega) le_rfl

theorem res_eq_mk (hP : P.Monic) (h : AdjoinRoot.mk P F = AdjoinRoot.mk P G) :
    res P F = res P G :=
  res_congr hP (AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, h, sub_self]))

theorem res_isUnit (hP : P.Monic) (h : IsUnit (AdjoinRoot.mk P F)) : IsUnit (res P F) := by
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨G, rfl⟩ := AdjoinRoot.mk_surjective u
  apply IsUnit.of_mul_eq_one (res P G)
  rw [← res_mul hP, ← res_one hP]
  exact res_eq_mk hP (by rw [map_mul, hu, map_one])

theorem res_factor (hP : P.Monic) {r : R} {u : AdjoinRoot P} (hu : IsUnit u)
    (h : AdjoinRoot.mk P F = AdjoinRoot.of P r * u) :
    ∃ c : R, IsUnit c ∧ res P F = r ^ P.natDegree * c := by
  obtain ⟨G, rfl⟩ := AdjoinRoot.mk_surjective u
  refine ⟨res P G, res_isUnit hP hu, ?_⟩
  rw [← res_C hP, ← res_mul hP]
  exact res_eq_mk hP (by rw [map_mul, AdjoinRoot.mk_C, h])

theorem eval_dvd_res (hP : 0 < P.natDegree) {x : R} (hx : eval x P = 0)
    (F : R[X]) : eval x F ∣ res P F := by
  obtain ⟨U,V,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant P F le_rfl le_rfl (Or.inl hP.ne')
  have hv := congrArg (eval x) he
  rw [eval_add, eval_mul, hx, zero_mul, zero_add, eval_mul, eval_C] at hv
  exact ⟨eval x V, hv.symm⟩

end KorasRussell.Cylinders.Separated
