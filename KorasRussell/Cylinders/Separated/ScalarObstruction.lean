module

public import KorasRussell.Cylinders.Separated.Monic
public import KorasRussell.Cylinders.Separated.Ordering

/-!
# Exclusion of separated scalar polynomials

For every free-variable decomposition of the one-cylinder, x cannot be
a nonconstant scalar polynomial of the free variable up to an affine
change with coefficients from the base. This includes all positive powers
and implies the corresponding statement for global slices.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell

universe u

variable (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
variable [CommRing T] [Algebra k T]
variable (p q d : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)

include hp hq hc hd

/-- No separated form with a nonconstant scalar polynomial exists. -/
theorem cylinderXNotSeparated (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X])
    (a b : T) (ha : a ≠ 0) (P : Polynomial k) (hP : 0 < P.natDegree) :
    φ (C (KR.x k p q d)) ≠ C a * P.map (algebraMap k T) + C b := by
  intro he
  obtain ⟨M,hM⟩ := Cylinders.Separated.ordered hp hq hc hd φ
  exact M.excluded_scalar hP ha (b := b) (hM.trans he)

/-- In particular, x is never a single nonconstant power plus a base function. -/
theorem cylinderXNotPower (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X])
    (a b : T) (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) :
    φ (C (KR.x k p q d)) ≠ C a * X ^ n + C b := by
  have he := cylinderXNotSeparated k T p q d hp hq hc hd φ a b ha (X^n)
    (by rw [natDegree_X_pow]; exact hn)
  rwa [Polynomial.map_pow, map_X] at he

/-- Even a base-dependent translation of the free variable is allowed. -/
theorem cylinderXNotShiftedPower (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X])
    (a b r : T) (ha : a ≠ 0) (n : ℕ) (hn : 0 < n) :
    φ (C (KR.x k p q d)) ≠ C a * (X-C r) ^ n + C b := by
  intro he
  let ψ := (taylorEquiv r).restrictScalars k
  apply cylinderXNotPower k T p q d hp hq hc hd (φ.trans ψ) a b ha n hn
  rw [AlgEquiv.trans_apply, he, map_add, map_mul, map_pow, map_sub]
  change taylor r (C a) * (taylor r X - taylor r (C r)) ^ n + taylor r (C b) = _
  rw [taylor_C, taylor_X, taylor_C, add_sub_cancel_right, taylor_C]

/-- In a slice decomposition the two coefficients may be arbitrary
invariants of the locally nilpotent derivation. -/
theorem sliceXNotSeparated
    (E : Derivation k (Polynomial (KR k p q d)) (Polynomial (KR k p q d)))
    (hn : LND.LocallyNilpotent (k := k) (B := Polynomial (KR k p q d)) E)
    (w a b : Polynomial (KR k p q d)) (hw : E w = 1) (ha : E a = 0) (hb : E b = 0)
    (hne : a ≠ 0) (P : Polynomial k) (hP : 0 < P.natDegree) :
    C (KR.x k p q d) ≠ a * aeval w P + b := by
  intro he
  let S := LND.constants (k := k) (B := Polynomial (KR k p q d)) E
  let A : S := ⟨a,ha⟩
  let B : S := ⟨b,hb⟩
  let e : Polynomial S ≃ₐ[S] Polynomial (KR k p q d) := LND.sliceEquiv hn hw
  let φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial S := AlgEquiv.restrictScalars (S := S) k e.symm
  have hA : A ≠ 0 := fun h => hne (congrArg Subtype.val h)
  apply cylinderXNotSeparated k S p q d hp hq hc hd φ A B hA P hP
  change e.symm _ = _
  rw [AlgEquiv.symm_apply_eq]
  change C (KR.x k p q d) = Polynomial.aeval (R := S) w
    (C A * P.map (algebraMap k S) + C B)
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_map_algebraMap S]
  exact he

end KorasRussell
