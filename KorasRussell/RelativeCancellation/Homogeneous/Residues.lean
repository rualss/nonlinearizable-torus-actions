module

public import KorasRussell.RelativeCancellation.Homogeneous.Axes
public import KorasRussell.RelativeCancellation.Homogeneous.Divisors

/-! The two residues of a polynomial satisfying the path comparison are polynomials
in the remaining marked function. -/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

universe u

variable {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L] {m r n N : ℕ}
    {p : Cylinder k n}

theorem order_gt (hm : 2 ≤ m) (hr : 2 ≤ r) : r < m*r-1 := by
  have hh : 2*r ≤ m*r := Nat.mul_le_mul_right _ hm
  omega

theorem Contact.valueX (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p (N+1))
    (φ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) = 0) (hv : φ (V k n m r) ≠ 0)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (m*r-1)) :
    φ p = aeval (ζ * φ (x k n)) (alongX k n p) := by
  have hx := x_nonzero hm hr φ hu hv
  obtain ⟨hs,hv'⟩ := value_on_u hm hr φ hu hx
  have hd := order_gt hm hr
  have hζ' := hζ.ne_zero (by omega)
  have he := sectionX (k := k) (n := n) hm hr _ (mul_ne_zero hζ' hx)
  rw [alongX_eval]
  apply h.on_u hm hr φ _ hu hv he.1
  · rw [he.2.2, mul_pow, hζ.pow_eq_one, one_mul, hv']
  · rw [hs, he.2.1, mul_pow]
    intro heq
    have hh := mul_right_cancel₀ (pow_ne_zero r hx) (heq.symm.trans (one_mul _).symm)
    exact Nat.not_dvd_of_pos_of_lt (by omega) hd ((hζ.pow_eq_one_iff_dvd r).mp hh)

theorem Contact.valueY (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p (N+1))
    (φ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) ≠ 0) (hv : φ (V k n m r) = 0)
    {a : L} (hua : φ (U k n m) = -a^m) (hsa : φ (S k n m r) = -a^m*a)
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    φ p = aeval (ζ*a) (alongY k n p) := by
  have ha : a ≠ 0 := fun h => hu (by rw [hua,h,zero_pow (show m ≠ 0 by omega),neg_zero])
  have he := sectionY (k := k) (n := n) m hr (ζ*a)
  rw [alongY_eval]
  apply h.on_v hm hr φ _ hu hv _ he.2.2
  · rw [hsa, he.2.1, mul_pow, hζ.pow_eq_one, one_mul]
    intro heq
    have hh := mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero m ha)) heq
    exact hζ.ne_one hm (mul_right_cancel₀ ha (hh.symm.trans (one_mul _).symm))
  · rw [he.1, mul_pow, hζ.pow_eq_one, one_mul, hua]

variable [IsAlgClosed k]

theorem Contact.residueU (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p (N+1)) :
    ∃ Q : k[X], U k n m ∣ p - aeval (V k n m r) Q := by
  have hd := order_gt hm hr
  have : NeZero (m*r-1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (m*r-1)
  have he (a : k) (ha : a ≠ 0) : eval a (alongX k n p) = eval (ζ*a) (alongX k n p) := by
    let φ := point (k := k) a 0 0 (0 : Fin n → k)
    obtain ⟨hu, _, hv⟩ := sectionX (k := k) (n := n) hm hr a ha
    have hv' : φ (V k n m r) ≠ 0 := hv.symm ▸ pow_ne_zero _ ha
    have hh := h.valueX hm hr φ hu hv' hζ
    change aeval a (alongX k n p) = aeval (ζ*a) (alongX k n p)
    rw [alongX_eval]
    simpa only [φ,point_x] using hh
  obtain ⟨Q,hQ⟩ := invariant_expansion (by omega) hζ _ he
  refine ⟨Q, dvd_by_points k (U_squarefree k n m)
    (U_relPrime_V k n m r (by omega) (by omega)) ?_⟩
  intro L hL hA φ hu hv
  have hζ' := hζ.map_of_injective (algebraMap k L).injective
  obtain ⟨_, hh⟩ := value_on_u hm hr φ hu (x_nonzero hm hr φ hu hv)
  rw [map_sub, ← aeval_algHom_apply, h.valueX hm hr φ hu hv hζ',
    hQ, expand_aeval, mul_pow, hζ'.pow_eq_one, one_mul, hh, sub_self]

theorem Contact.residueV (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p (N+1)) :
    ∃ P : k[X], V k n m r ∣ p - aeval (-U k n m) P := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k m
  have he (a : k) (ha : a ≠ 0) : eval a (alongY k n p) = eval (ζ*a) (alongY k n p) := by
    let φ := point (k := k) 0 a 0 (0 : Fin n → k)
    obtain ⟨hu, hs, hv⟩ := sectionY (k := k) (n := n) m hr a
    have hu' : φ (U k n m) ≠ 0 := hu.symm ▸ neg_ne_zero.mpr (pow_ne_zero _ ha)
    change aeval a (alongY k n p) = aeval (ζ*a) (alongY k n p)
    rw [alongY_eval]
    exact h.valueY hm hr φ hu' hv hu hs hζ
  obtain ⟨P,hP⟩ := invariant_expansion (by omega) hζ _ he
  refine ⟨P, dvd_by_points k (V_squarefree k n m r (by omega) (by omega))
    (U_relPrime_V k n m r (by omega) (by omega)).symm ?_⟩
  intro L hL hA φ hv hu
  have hζ' := hζ.map_of_injective (algebraMap k L).injective
  obtain ⟨a, _, hua,hsa⟩ := value_on_v hm hr φ hu hv
  rw [map_sub, ← aeval_algHom_apply, map_neg, h.valueY hm hr φ hu hv hua hsa hζ',
    hP, expand_aeval, mul_pow, hζ'.pow_eq_one, one_mul, hua, neg_neg, sub_self]

end KorasRussell.Relative.Homogeneous
