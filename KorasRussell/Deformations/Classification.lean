module

public import KorasRussell.Deformations.Isomorphism

/-!
# Classification of cylinders over the x-line

The criterion works for any common positive number of free variables.
At level zero we retain the necessary condition only. Nonvanishing of
the constant term of Q suffices since the criterion forces the same
nonvanishing for P.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  (p q d e : ℕ) (Q P : Trio k)
  (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e)
  (hQ : originValue Q ≠ 0)

include hp hq hc hd he hQ

theorem classification :
    (∃ φ : Polynomial (Base p q e P) ≃ₐ[k] Polynomial (Base p q d Q),
        φ (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q)) ↔
      ∃ c : k, c ≠ 0 ∧
        at3 P 0 (C c^q*X 0) (C c^p*X 1) - C c^(p*q)*at3 Q 0 (X 0) (X 1)
          ∈ (Ideal.span {X 0^(p-1), X 1^(q-1)} : Ideal (Plane k)) := by
  constructor
  · rintro ⟨φ,hφ⟩
    obtain ⟨E,hE⟩ := extend_marked (k := k) (A := Base p q e P) (B := Base p q d Q) 0 φ hφ
    exact necessary hp hq hc hd he E hE
  · rintro ⟨c,hc',h⟩
    exact sufficient (by omega : 0 < p) (by omega : 0 < q) hd he hQ hc' h

theorem stable_classification (m : ℕ) (hm : 0 < m) :
    (∃ φ : MvPolynomial (Fin m) (Base p q e P) ≃ₐ[k] MvPolynomial (Fin m) (Base p q d Q),
        φ (C (x p q e P)) = C (x p q d Q)) ↔ ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c := by
  constructor
  · rintro ⟨E,hE⟩
    exact necessary hp hq hc hd he E hE
  · intro h
    obtain ⟨φ,hφ⟩ := (classification p q d e Q P hp hq hc hd he hQ).mpr h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    exact extend_marked (k := k) (A := Base p q e P) (B := Base p q d Q) n φ hφ

theorem over_axis :
    letI := lineAlgebra k (Polynomial.C (x p q e P))
    letI := lineAlgebra k (Polynomial.C (x p q d Q))
    Nonempty (Polynomial (Base p q e P) ≃ₐ[Polynomial k] Polynomial (Base p q d Q)) ↔
      ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c := by
  let _ := lineAlgebra k (Polynomial.C (x p q e P))
  let _ := lineAlgebra k (Polynomial.C (x p q d Q))
  rw [← show (∃ φ : Polynomial (Base p q e P) ≃ₐ[k] Polynomial (Base p q d Q),
          φ (Polynomial.C (x p q e P)) = Polynomial.C (x p q d Q)) ↔
          ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c from classification p q d e Q P hp hq hc hd he hQ]
  constructor
  · rintro ⟨φ⟩
    have H (F : Polynomial k) :
        φ (Polynomial.aeval (R := k) (Polynomial.C (x p q e P)) F) =
          Polynomial.aeval (Polynomial.C (x p q d Q)) F := φ.commutes F
    have hc (a : k) : φ (algebraMap k _ a) = algebraMap k _ a := by
      simpa only [Polynomial.aeval_C] using H (Polynomial.C a)
    exact ⟨AlgEquiv.ofCommutes φ.toRingEquiv hc,by
      change φ _ = _
      simpa only [Polynomial.aeval_X] using H Polynomial.X⟩
  · rintro ⟨φ,hφ⟩
    exact ⟨overLine (k := k) (A := Polynomial (Base p q e P)) (B := Polynomial (Base p q d Q))
      (Polynomial.C (x p q e P)) (Polynomial.C (x p q d Q)) φ hφ⟩

end KorasRussell.Deformations
