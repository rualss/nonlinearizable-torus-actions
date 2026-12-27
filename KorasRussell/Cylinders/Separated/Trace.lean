module

public import KorasRussell.Cylinders.Separated.Correspondence

/-!
# The linear coefficient of a polynomial norm

The trace of F on the monic relation P is represented by the coefficient
of V in the resultant of P(U) and 1+VF(U). This expression commutes
with every specialization to a nontrivial coefficient algebra.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The linear coefficient of the norm in a separate parameter. -/
def traceRes (P F : R[X]) : R :=
  (res (P.map C) ((1 : Polynomial R[X]) + C X * F.map C)).coeff 1

variable {P : R[X]}

theorem map_traceRes [Nontrivial S] (hP : P.Monic) (φ : R →+* S) (F : R[X]) :
    φ (traceRes P F) = traceRes (P.map φ) (F.map φ) := by
  let ψ := mapRingHom φ
  have he : ψ.comp C = C.comp φ := RingHom.ext fun r => map_C φ
  rw [traceRes, ← coeff_map]
  change (ψ _).coeff _ = _
  rw [map_res (hP.map C) ψ, traceRes, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_one, map_C, map_map, map_map, he,
    show ψ X = X from map_X _, map_map, map_map]

private theorem coeff_product_one (F G : R[X]) :
    (F * G).coeff 1 = F.coeff 0 * G.coeff 1 + F.coeff 1 * G.coeff 0 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => F.coeff i * G.coeff j)]
  simp [Finset.sum_range_succ]

theorem coeff_linear_product (r : R) (G : R[X]) :
    ((1 + X * C r) * G).coeff 0 = G.coeff 0 ∧
    ((1 + X * C r) * G).coeff 1 = G.coeff 1 + r * G.coeff 0 := by
  rw [coeff_product_one]
  simp [Polynomial.coeff_one]

private theorem coeff_linear_power (r : R) (n : ℕ) :
    ((1 + X * C r)^n).coeff 0 = 1 ∧ ((1 + X * C r)^n).coeff 1 = n * r := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ']
    obtain ⟨h₀,h₁⟩ := coeff_linear_product r ((1+X*C r)^n)
    rw [h₀, h₁, ih.1, ih.2, Nat.cast_succ, add_mul, one_mul, mul_one]
    exact ⟨rfl,rfl⟩

theorem traceRes_C [Nontrivial R] (hP : P.Monic) (r : R) :
    traceRes P (C r) = P.natDegree * r := by
  have h : (1 : Polynomial R[X]) + C X * (C r).map C = C (1 + X * C r) := by
    rw [map_C, map_add, map_one, map_mul]
  rw [traceRes, h, res_C (hP.map C), hP.natDegree_map]
  exact (coeff_linear_power r _).2

def traceP (P G : R[X]) := traceRes (relation P C P) (G.map C)

theorem traceP_inParameter [Nontrivial R] (hm : P.Monic) (hp : 0 < P.natDegree)
    (G : R[X]) : InParameter P (traceP P G) := by
  let ψ := (aeval P : R[X] →ₐ[R] R[X]).toRingHom
  have hc : ψ.comp C = C := RingHom.ext (fun c => aeval_C P c)
  have he : ψ X = P := aeval_X P
  refine ⟨traceRes (relation P C X) (G.map C), ?_⟩
  rw [comp_eq_aeval]
  change ψ _ = _
  rw [map_traceRes (relation_monic hm hp C X), map_relation, map_map, he, hc, traceP]

theorem map_traceP [Nontrivial R] [Nontrivial S] (hm : P.Monic) (hp : 0 < P.natDegree)
    (φ : R[X] →+* S) (G : R[X]) :
    φ (traceP P G) = traceRes (relation P (φ.comp C) (φ P)) (G.map (φ.comp C)) := by
  rw [traceP, map_traceRes (relation_monic hm hp C P), map_relation, map_map]

end KorasRussell.Cylinders.Separated
