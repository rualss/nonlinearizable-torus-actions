module

public import KorasRussell.RelativeCancellation.Homogeneous.Matching
public import KorasRussell.RelativeCancellation.Homogeneous.Filtered

/-!
# Recovering the marked triple

The new slice differs from the original one by a multiple of uv. All three
new functions therefore belong to the original cylinder algebra. Their
initial components agree with the old coordinates.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {B : Type*} [CommRing B] [IsDomain B] [UniqueFactorizationMonoid B]

omit [IsDomain B] [UniqueFactorizationMonoid B] in
theorem lift_x {m : ℕ} {u v s x σ : B} (h : x*v = s^m + u*u^m)
    (hσ : u*v ∣ σ-s) : ∃ a : B, a*v = σ^m + u*u^m ∧ u ∣ a-x := by
  obtain ⟨q,hq⟩ := hσ.trans (show σ-s ∣ σ^m-s^m from sub_dvd_pow_sub_pow _ _ _)
  exact ⟨x+u*q, by linear_combination h - hq, ⟨q,add_sub_cancel_left _ _⟩⟩

omit [IsDomain B] [UniqueFactorizationMonoid B] in
theorem lift_y {r : ℕ} {u v x y a σ : B} (ha : u ∣ a-x) (hσ : u*v ∣ σ-mid r x y u) :
    ∃ b : B, mid r a b u = σ := by
  have hh : u ∣ σ - a^r := by
    have h₁ := (dvd_mul_right u v).trans hσ
    have h₂ := ha.trans (show a-x ∣ a^r-x^r from sub_dvd_pow_sub_pow _ _ _)
    have h₃ : σ-a^r = (σ-mid r x y u) + u*y - (a^r-x^r) := by unfold mid; ring
    rw [h₃]
    exact dvd_sub (dvd_add h₁ (dvd_mul_right u y)) h₂
  obtain ⟨b,hb⟩ := hh
  exact ⟨b,by rw [mid, ← hb, add_sub_cancel]⟩

theorem lift_z {m r : ℕ} (hr : 0 < r) {u v a b : B} (ha : a ≠ 0)
    (hc : IsRelPrime a u) (h : a*v = mid r a b u ^ m + u*u^m) :
    ∃ c : B, Model.first m a b c = u ∧ last m r a b c u = v := by
  have hd : a ∣ u^m * (u+b^m) := by
    refine ⟨v - last m r a b 0 u, ?_⟩
    rw [mul_sub, h, identity m r hr, Model.first]
    ring
  obtain ⟨c,hc⟩ := hc.pow_right.dvd_of_dvd_mul_left hd
  have hu : Model.first m a b c = u := by rw [Model.first, ← hc, add_sub_cancel_right]
  refine ⟨c,hu,mul_left_cancel₀ ha ?_⟩
  rw [identity m r hr, hu, h]

variable {k : Type*} [Field k] {m r n : ℕ}

theorem recovered (hm : 2 ≤ m) (hr : 2 ≤ r) {σ : Cylinder k n}
    (hσ : speed k n m r ∣ σ-S k n m r) :
    ∃ a b c : Cylinder k n,
      Model.first m a b c = U k n m ∧ mid r a b (U k n m) = σ ∧
      last m r a b c (U k n m) = V k n m r ∧
      (scaling k n m r).Starts a (wx m) (x k n) ∧
      (scaling k n m r).Starts b r (y k n) ∧
      (scaling k n m r).Starts c (wz m r) (z k n) := by
  let ρ := scaling k n m r
  let u := U k n m
  let v := V k n m r
  let s := S k n m r
  have hu₀ : u ≠ 0 := U_ne_zero _ _ _
  have hv₀ : v ≠ 0 := V_ne_zero _ _ _ _ (by omega) (by omega)
  have hx₀ : x k n ≠ 0 := (map_ne_zero_iff _ (C_injective _ _)).mpr (X_ne_zero _)
  have hu : ρ.Pure u (wu m r) := pure_U _ _ _ _ hm hr
  have hv : ρ.Pure v (wv m r) := pure_V _ _ _ _ hm hr
  have hs : ρ.Pure s (ws m r) := pure_S _ _ _ _ hm hr
  have hσ' := Scaling.congruent_starts hs hu hv (positive_shift hm hr) hσ
  have h : x k n * v = s^m + u*u^m := relation k n m r (by omega)
  obtain ⟨a,ha,ha'⟩ := lift_x h hσ
  have h₁ : ρ.Starts a (wx m) (x k n) := by
    apply hv.starts.cancel hv₀
    rw [mul_comm v a, mul_comm v (x k n), ha, h, add_comm (wv m r), wx_wv hm hr]
    apply (hσ'.pow m).add
    rw [show ws m r * m = wu m r + wu m r * m by unfold ws wu; ring]
    exact (hu.mul (hu.pow m)).starts
  have ha₀ : a ≠ 0 := by
    intro hz
    have hh := h₁.top
    rw [hz, map_zero, Polynomial.coeff_zero] at hh
    exact hx₀ hh.symm
  obtain ⟨b,hb⟩ := lift_y (r := r) (x := x k n) (y := y k n) ha' (v := v) hσ
  have h₂ : ρ.Starts b r (y k n) := by
    apply hu.starts.cancel hu₀
    have hh : ρ.Starts (σ-a^r) (ws m r) (s-x k n^r) := hσ'.sub (h₁.pow r)
    rw [← hb, mid, add_sub_cancel_left, show s = x k n^r + u*y k n from rfl,
      add_sub_cancel_left] at hh
    rwa [show wu m r+r = ws m r by unfold wu ws; ring]
  have hcop : IsRelPrime a u := by
    obtain ⟨d,hd⟩ := ha'
    rw [sub_eq_iff_eq_add'.mp hd]
    exact (U_relPrime_x k n m).symm.add_mul_left_left _
  obtain ⟨c,hc,hc'⟩ := lift_z (r := r) (m := m) (v := v) (b := b) (by omega) ha₀ hcop
    (by rwa [hb])
  refine ⟨a,b,c,hc,hb,hc',h₁,h₂,?_⟩
  apply h₁.cancel hx₀
  have he : x k n * z k n = u + y k n ^ m := sub_eq_iff_eq_add.mp (U_eq _ _ _).symm
  have he' : a*c = u+b^m := sub_eq_iff_eq_add.mp hc
  rw [he, he', wx_wz hm hr]
  exact hu.starts.add (by simpa only [wu,mul_comm r m] using h₂.pow m)

end KorasRussell.Relative.Homogeneous
