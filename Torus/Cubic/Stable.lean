module

public import Torus.Cubic.Translation

/-! # A coordinate after adjoining one variable -/

@[expose] public section
noncomputable section
namespace Torus.Cubic.Cylinder
open MvPolynomial

/-- Write the branch as y + x L(y). -/
def L (q : D) : D := x*(vv x q z u * ww x q z u)^2
def g (q : D) : D := q + x*L q

theorem gy : g y = F := by
  unfold g L F branch
  ring

theorem congr_L {q r b : D} (h : b ∣ q-r) : b ∣ L q - L r := by
  let J := Ideal.span {b}
  have he : Ideal.Quotient.mk J q = Ideal.Quotient.mk J r :=
    Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq.mp
  dsimp only [J] at he
  simp only [L,ww,vv,pp,map_mul,map_add,map_sub,map_pow,he]

/-- Iteration of q ↦ r − x L(q) gains one power of x per step. -/
def G (r : D) : ℕ → D
  | 0 => 0
  | i+1 => r - x*L (G r i)

theorem left (i : ℕ) (hi : i ≤ 16) : x^i ∣ y - G a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ha : a = y+x*L y+x^16*s := by rw [a,← gy,g]
    rw [G,show y - (a - x*L (G a i)) =
      x*(L (G a i) - L y) - x^16*s by rw [ha]; ring]
    apply dvd_sub
    · rw [pow_succ']
      exact mul_dvd_mul (dvd_refl x) (congr_L (dvd_sub_comm.mp (ih (by omega))))
    · exact dvd_mul_of_dvd_left (pow_dvd_pow _ hi) _

theorem right (r : D) (i : ℕ) : x^i ∣ r - g (G r i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hh : x^i ∣ G r (i+1) - G r i := by
      rwa [G,sub_right_comm,← sub_add_eq_sub_sub]
    rw [g,show r - (G r (i+1) + x*L (G r (i+1))) =
        x*(L (G r i) - L (G r (i+1))) by rw [G]; ring,pow_succ']
    exact mul_dvd_mul (dvd_refl _) (congr_L (dvd_sub_comm.mp hh))

theorem reverse : x^16 ∣ y - g (G y 16 + x^16*s) := by
  have hh : x^16 ∣ G y 16 + x^16*s - G y 16 := by
    rw [add_sub_cancel_left]; exact dvd_mul_right _ _
  have hr := right y 16
  rw [g] at hr ⊢
  convert dvd_sub (dvd_sub hr (dvd_mul_right (x^16) s))
    (dvd_mul_of_dvd_right (congr_L hh) x) using 1
  ring

theorem map_L (φ : D →ₐ[ℂ] D) (hx : φ x = x) (hz : φ z = z) (hu : φ u = u) (b : D) :
    φ (L b) = L (φ b) := by
  simp only [L,vv,ww,pp,map_mul,map_add,map_sub,map_pow,hx,hz,hu]

theorem map_G (φ : D →ₐ[ℂ] D) (hx : φ x = x) (hz : φ z = z) (hu : φ u = u)
    (b : D) (i : ℕ) : φ (G b i) = G (φ b) i := by
  induction i with
  | zero => simp [G]
  | succ i ih => rw [G,G,map_sub,map_mul,hx,map_L φ hx hz hu,ih]

theorem coordinate_a : ∃ j : D ≃ₐ[ℂ] D, j y = a := by
  obtain ⟨b,hb⟩ := left 16 le_rfl
  obtain ⟨c,hc⟩ := reverse
  let φ : D →ₐ[ℂ] D := aeval ![x,a,z,u,b]
  have hx : φ x = x := aeval_X _ _
  have hy : φ y = a := aeval_X _ _
  have hz : φ z = z := aeval_X _ _
  have hu : φ u = u := aeval_X _ _
  have hs : φ s = b := aeval_X _ _
  have hy' : φ (G y 16+x^16*s) = y := by
    rw [map_add,map_G φ hx hz hu,map_mul,map_pow,hx,hs,hy,← hb,add_sub_cancel]
  have hs' : φ c = s := by
    apply mul_left_cancel₀ (pow_ne_zero 16 xn)
    have h := congrArg φ hc
    rw [map_sub,hy,g,map_add,map_mul,map_L φ hx hz hu,hy',map_mul,map_pow,hx] at h
    change a - g y = x^16 * φ c at h
    rw [← h,gy,a,add_sub_cancel_left]
  have hall (i : Fin 5) : X i ∈ φ.range := by
    fin_cases i
    · exact ⟨x,hx⟩
    · exact ⟨_,hy'⟩
    · exact ⟨z,hz⟩
    · exact ⟨u,hu⟩
    · exact ⟨_,hs'⟩
  have sur : Function.Surjective φ := by
    intro q
    change q ∈ φ.range
    induction q using MvPolynomial.induction_on with
    | C c => exact φ.range.algebraMap_mem c
    | add _ _ h k => exact φ.range.add_mem h k
    | mul_X _ i h => exact φ.range.mul_mem h (hall i)
  exact ⟨AlgEquiv.ofBijective φ ⟨hopfian φ.toRingHom sur,sur⟩,hy⟩

theorem coordinate : ∃ j : D ≃ₐ[ℂ] D, j y = F := by
  obtain ⟨j,hj⟩ := coordinate_a
  exact ⟨j.trans translate,by rw [AlgEquiv.trans_apply,hj,translate_a]⟩

end Torus.Cubic.Cylinder
