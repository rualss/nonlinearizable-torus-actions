module

public import KorasRussell.RelativeCancellation.Homogeneous.Contact
public import KorasRussell.RelativeCancellation.Homogeneous.Paths
public import KorasRussell.RelativeCancellation.Homogeneous.Weights

/-!
# Comparing field-valued points on the two axes

Two points of the same marked fibre, with different S values, can be
compared at the closed point of two transverse polynomial paths. This
uses no extension of a local analytic section.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

universe u

variable {k L : Type u} [Field k] [CharZero k] [Field L] [Algebra k L] {m r n : ℕ}

omit [CharZero k] in
theorem value_U (φ : Cylinder k n →ₐ[k] L) (m : ℕ) :
    φ (U k n m) = Model.first m (φ (x k n)) (φ (y k n)) (φ (z k n)) := by
  simp only [U_eq, Model.first, map_sub, map_mul, map_pow]

omit [CharZero k] in
theorem value_S (φ : Cylinder k n →ₐ[k] L) (m r : ℕ) :
    φ (S k n m r) = mid r (φ (x k n)) (φ (y k n)) (φ (U k n m)) := by
  simp only [S,mid,map_add,map_mul,map_pow]

omit [CharZero k] in
theorem value_V (φ : Cylinder k n →ₐ[k] L) (m r : ℕ) (hr : 0 < r) :
    φ (V k n m r) = last m r (φ (x k n)) (φ (y k n)) (φ (z k n)) (φ (U k n m)) := by
  rw [V_eq _ _ _ _ hr]
  exact map_last φ.toRingHom _ _ _ _ _ _

omit [CharZero k] in
theorem lift_coordinates (φ : Cylinder k n →ₐ[k] L)
    {a b c u v : L[X]} (hr : 0 < r) (ha : eval 0 a = φ (x k n))
    (hb : eval 0 b = φ (y k n)) (hc : eval 0 c = φ (z k n))
    (hu : Model.first m a b c = u) (hv : last m r a b c u = v) :
    ∃ ψ : Cylinder k n →ₐ[k] L[X], ψ (U k n m) = u ∧ ψ (V k n m r) = v ∧
        ∀ p, eval 0 (ψ p) = φ p := by
  let l := fun i : Fin n => C (φ (MvPolynomial.X i))
  let ψ := point (k := k) a b c l
  let ε := (aeval (R := L) (0 : L)).restrictScalars k
  have he : ε.comp ψ = φ := by
    apply point_ext
    · change eval 0 (point a b c l (x k n)) = _
      rw [point_x,ha]
    · change eval 0 (point a b c l (y k n)) = _
      rw [point_y,hb]
    · change eval 0 (point a b c l (z k n)) = _
      rw [point_z,hc]
    · intro i
      change eval 0 (point (k := k) a b c l (MvPolynomial.X i)) = _
      rw [point_X]
      exact eval_C
  refine ⟨ψ, (point_U _ _ _ _ _).trans hu, ?_, DFunLike.congr_fun he⟩
  unfold ψ
  rw [point_V _ _ _ _ _ _ hr, hu, hv]

omit [CharZero k] in
theorem x_nonzero (hm : 2 ≤ m) (hr : 2 ≤ r)
    (φ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) = 0) (hv : φ (V k n m r) ≠ 0) :
    φ (x k n) ≠ 0 := by
  intro hx
  rw [value_V φ m r (by omega), hu, hx, last, zero_pow (show m ≠ 0 by omega),
    zero_pow (show r-1 ≠ 0 by omega), zero_mul, zero_mul, zero_add] at hv
  exact hv rfl

theorem transverse_U (hm : 2 ≤ m) (hr : 2 ≤ r)
    (φ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) = 0) (hv : φ (V k n m r) ≠ 0) :
    ∃ ψ : Cylinder k n →ₐ[k] L[X], ψ (U k n m) = X ∧ ψ (V k n m r) = C (φ (V k n m r)) ∧
        ∀ p, eval 0 (ψ p) = φ p := by
  have : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  have h₀ := (value_U φ m).symm.trans hu
  rw [Model.first, sub_eq_zero] at h₀
  have he := congrArg φ (relation k n m r (by omega))
  simp only [map_mul, map_add, map_pow, value_S, mid, hu, zero_mul, add_zero] at he
  obtain ⟨a,b,c,ha,hb,hc,hu',hv'⟩ := pathU hm hr (x_nonzero hm hr φ hu hv) hv h₀ he
  exact lift_coordinates φ (by omega) ha hb hc hu' hv'

theorem transverse_V (hm : 2 ≤ m) (hr : 2 ≤ r)
    (φ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) ≠ 0) (hv : φ (V k n m r) = 0) :
    ∃ ψ : Cylinder k n →ₐ[k] L[X], ψ (U k n m) = C (φ (U k n m)) ∧ ψ (V k n m r) = X ∧
        ∀ p, eval 0 (ψ p) = φ p := by
  have : CharZero L := (RingHom.charZero_iff (algebraMap k L).injective).mp inferInstance
  have he := congrArg φ (relation k n m r (by omega))
  simp only [map_mul, map_add, map_pow, value_S, mid, hv, mul_zero] at he
  rw [value_V φ m r (by omega)] at hv
  obtain ⟨a,b,c,ha,hb,hc,hu',hv'⟩ := pathV hm hr hu he.symm hv
  exact lift_coordinates φ (by omega) ha hb hc hu' hv'

variable {N : ℕ} {p : Cylinder k n}

theorem Contact.on_u (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p (N+1))
    (φ ψ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) = 0) (hv : φ (V k n m r) ≠ 0)
    (hu' : ψ (U k n m) = 0) (hv' : ψ (V k n m r) = φ (V k n m r))
    (hne : φ (S k n m r) ≠ ψ (S k n m r)) : φ p = ψ p := by
  obtain ⟨Φ, ha, hb, hΦ⟩ := transverse_U hm hr φ hu hv
  obtain ⟨Ψ, hc, hd, hΨ⟩ := transverse_U hm hr ψ hu' (hv'.symm ▸ hv)
  rw [← hΦ, ← hΨ]
  apply h.at_zero Φ Ψ (ha.trans hc.symm) (by rw [hb, hd, hv'])
  · exact ⟨_, hv, by rw [map_mul, ha, hb]⟩
  · rwa [hΦ, hΨ]

theorem Contact.on_v (hm : 2 ≤ m) (hr : 2 ≤ r)
    (h : Contact k (U k n m) (V k n m r) (S k n m r) p (N+1))
    (φ ψ : Cylinder k n →ₐ[k] L) (hu : φ (U k n m) ≠ 0) (hv : φ (V k n m r) = 0)
    (hu' : ψ (U k n m) = φ (U k n m)) (hv' : ψ (V k n m r) = 0)
    (hne : φ (S k n m r) ≠ ψ (S k n m r)) : φ p = ψ p := by
  obtain ⟨Φ, ha, hb, hΦ⟩ := transverse_V hm hr φ hu hv
  obtain ⟨Ψ, hc, hd, hΨ⟩ := transverse_V hm hr ψ (hu'.symm ▸ hu) hv'
  rw [← hΦ, ← hΨ]
  apply h.at_zero Φ Ψ (by rw [ha, hc, hu']) (hb.trans hd.symm)
  · exact ⟨_, hu, by rw [map_mul, ha, hb, mul_comm]⟩
  · rwa [hΦ, hΨ]

end KorasRussell.Relative.Homogeneous
