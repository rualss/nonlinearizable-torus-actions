module

public import KorasRussell.Cylinders.Separated.ScalarObstruction

/-! # A base-dependent centre for every scalar polynomial -/

public section
noncomputable section

namespace KorasRussell
open Polynomial
universe u

theorem cylinderXNotTranslated (k T : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing T] [Algebra k T] (p q d : ℕ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) (a b r : T) (ha : a ≠ 0)
    (P : Polynomial k) (hP : 0 < P.natDegree) :
    φ (C (KR.x k p q d)) ≠ C a * (P.map (algebraMap k T)).comp (X-C r) + C b := by
  intro he
  let ψ := (taylorEquiv r).restrictScalars k
  apply cylinderXNotSeparated k T p q d hp hq hc hd (φ.trans ψ) a b ha P hP
  rw [AlgEquiv.trans_apply,he,map_add,map_mul]
  change taylor r (C a) * taylor r ((P.map (algebraMap k T)).comp (X-C r)) +
    taylor r (C b) = _
  rw [taylor_C,taylor_C,taylor_apply,comp_assoc,sub_comp,X_comp,C_comp,add_sub_cancel_right,comp_X]

end KorasRussell
