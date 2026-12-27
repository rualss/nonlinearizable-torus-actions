module

public import ComplexityTwo.Roots
public import ComplexityTwo.Approx

/-!
The approximation stage from the hypersurface equation through a free
matrix with one pole bound, composed from the preceding individual results.
Here A is the chosen presentation, π : A → R is onto, and X lifts x.
-/
@[expose] public section

namespace ComplexityTwo.Bridge
open Rows Approx Gluing
noncomputable section

variable {A R K : Type*} [CommRing A] [CommRing R] [CommRing K]
variable {p q i j : ℕ}

theorem roots {x L : R} (hL : x ∣ L-1)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h₂p : IsUnit ((2*p : ℕ) : R)) (h₂q : IsUnit ((2*q : ℕ) : R)) :
    let a := algebraMap R (Hat x)
    ∃ l u v : Hat x, IsUnit l ∧ IsUnit u ∧ IsUnit v ∧
      a L = l^2 ∧ a L*(u^2)^p=1 ∧ a L*(v^2)^q=1 ∧
      (a x ∣ u^2-1) ∧ (a x ∣ v^2-1) := by
  intro a
  obtain ⟨u,hu,hu'⟩ := Roots.inverse_root hL h₂p
  obtain ⟨v,hv,hv'⟩ := Roots.inverse_root hL h₂q
  have hU := isUnit_iff_exists_inv.mpr ⟨u^(2*p),hu⟩
  have hu₀ : IsUnit u := (isUnit_pow_iff (Nat.mul_ne_zero (by decide : 2 ≠ 0) hp)).mp
    (isUnit_iff_exists_inv'.mpr ⟨a L,hu⟩)
  have hv₀ : IsUnit v := (isUnit_pow_iff (Nat.mul_ne_zero (by decide : 2 ≠ 0) hq)).mp
    (isUnit_iff_exists_inv'.mpr ⟨a L,hv⟩)
  refine ⟨a L*u^p,u,v,hU.mul (hu₀.pow p),hu₀,hv₀,?_,?_,?_,?_,?_⟩
  · rw [mul_pow,← pow_mul,Nat.mul_comm p 2,pow_two, mul_assoc,hu,mul_one]
  · rw [← pow_mul,hu]
  · rw [← pow_mul,hv]
  · exact dvd_trans hu' (sub_one_dvd_pow_sub_one u 2)
  · exact dvd_trans hv' (sub_one_dvd_pow_sub_one v 2)

def Approximates (f : A →+* R) (X : A) (G H : SL (Loc (f X))) : Prop :=
  ∃ d : ℕ, ∀ m : ℕ, ∃ P : SL (Loc X), ∀ j k : Fin 2,
    Bound X d (P j k) ∧ Bound X d (P⁻¹ j k) ∧
    Small (f X) m ((G * sl (induced f X) P) j k - H j k)

variable [IsDomain K]

/-- Every pair of completions of the two indicated rows has approximants. -/
theorem model (π : A →+* R) (hπ : Function.Surjective π) (X : A)
    (ι : K →+* Loc X) {I : K} (hI : I^2 = -1)
    [Nontrivial (Loc (algebraMap R (Hat (π X)) (π X)))]
    (hp : p ≠ 0) (hq : q ≠ 0) (hij : q*i = p*j+1)
    (h₂p : IsUnit ((2*p : ℕ) : R)) (h₂q : IsUnit ((2*q : ℕ) : R))
    (d : ℕ) (y w z t : R)
    (h : π X + w*t^q + y*z^p + w*y*(π X)^(d+2) = 0) :
    let x := π X
    let a := algebraMap R (Hat x)
    let f := a.comp π
    let m := inc (a x)
    let g := m.comp a
    let δ := (g x)^2 * (g x)^(d+1)
    let r := δ^(i+j+1)
    let U := (g t)^q+(g x)*(g x)^(d+1)*g y
    ∃ (Z T : Hat x) (ρ : Loc (a x)),
      (a x ∣ Z-a z) ∧ (a x ∣ T-a t) ∧ a x + a w*T^q + a y*Z^p = 0 ∧
      r^q*δ^j*ρ=1 ∧ IsCoprime (r*((g z)^i*(g t)^j)) (ρ*U) ∧
      IsCoprime (m Z) (m T) ∧
      ∀ G H : SL (Loc (a x)), G 0 0 = r*((g z)^i*(g t)^j) → G 0 1 = ρ*U →
        H 0 0 = m Z → H 0 1 = m T → Approximates f X G H := by
  intro x a f m g δ r U
  let L := 1 + x^(d+1)*w*y
  have hL : x ∣ L-1 := by
    refine ⟨x^d*w*y,?_⟩
    dsimp only [L]; rw [pow_succ]; ring
  obtain ⟨l,u,v,hl,hu,hv,hl',hu',hv',hu₁,hv₁⟩ := roots hL hp hq h₂p h₂q
  let Z := a z*u^2
  let T := a t*v^2
  have h0 : x + w*t^q + y*z^p + w*y*x*x^(d+1) = 0 := by
    change x+w*t^q+y*z^p+w*y*x^(d+2)=0 at h
    rw [pow_succ x (d+1)] at h
    linear_combination h
  have htarget : a x + a w*T^q + a y*Z^p = 0 := by
    have h' : x*L + w*t^q + y*z^p = 0 := by dsimp only [L]; linear_combination h0
    have he := congrArg a h'
    simp only [map_add,map_mul,map_pow,map_zero] at he
    have hunit := isUnit_iff_exists_inv.mpr ⟨(u^2)^p,hu'⟩
    apply hunit.mul_left_cancel
    dsimp only [T,Z]
    rw [mul_zero,mul_pow,mul_pow (a z)]
    linear_combination he + a w*(a t)^q*hv' + a y*(a z)^p*hu'
  have hg : g x+g w*(g t)^q+g y*(g z)^p+g w*g y*g x*(g x)^(d+1)=0 := by
    simpa only [map_add,map_mul,map_pow,map_zero] using congrArg g h0
  have hx : IsUnit (g x) := IsLocalization.Away.algebraMap_isUnit (a x)
  have hδ : IsUnit δ := (hx.pow 2).mul (hx.pow (d+1))
  have hr : IsUnit r := hδ.pow _
  obtain ⟨ρ,hρ⟩ := isUnit_iff_exists_inv.mp ((hr.pow q).mul (hδ.pow j))
  refine ⟨Z,T,ρ,?_,?_,htarget,hρ,?_,?_,?_⟩
  · change a x ∣ a z*u^2-a z
    rw [← mul_sub_one]
    exact hu₁.mul_left _
  · change a x ∣ a t*v^2-a t
    rw [← mul_sub_one]
    exact hv₁.mul_left _
  · obtain ⟨_,_,h₂,_,_⟩ := model_congruences hp hq hij hg r
    have hτ := (hr.pow p).mul (hδ.pow i)
    have hc := (coprime_product hτ h₂).of_mul_right_right.symm
    have hc' : IsCoprime (r*(g z^i*g t^j)) U := by
      cases p with
      | zero => contradiction
      | succ p => rw [pow_succ] at hc; exact hc.of_mul_left_right
    exact IsCoprime.mul_right ⟨0,r^q*δ^j,by rw [zero_mul,zero_add,hρ]⟩ hc'
  · have hh : g x+g w*(m T)^q+g y*(m Z)^p+g w*g y*g x*0=0 := by
      rw [mul_zero,add_zero]
      simpa only [g,a,RingHom.comp_apply,map_add,map_mul,map_pow,map_zero] using congrArg m htarget
    exact model_coprime hp hq hh hx (by simp)
  · intro G H hG₁ hG₂ hH₁ hH₂
    have hl'' : 1 + g x^(d+1)*g w*g y = (m l)^2 := by
      have hh := congrArg m hl'
      dsimp only [L] at hh
      simpa only [g,a,RingHom.comp_apply,map_add,map_one,map_mul,map_pow] using hh
    have hH₁' : H 0 0 = g z*(m u)^2 := by rw [hH₁]; dsimp only [Z]; rw [map_mul,map_pow]; rfl
    have hH₂' : H 0 1 = g t*(m v)^2 := by rw [hH₂]; dsimp only [T]; rw [map_mul,map_pow]; rfl
    obtain ⟨n,b,P,hP⟩ := series_change ((induced f X).comp ι) hI hp hq hij hg hx
      (hx.pow (d+1)) hl'' (hl.map m) (hu.map m) (hv.map m) G H hH₁' hH₂' hρ hG₁ hG₂
    exact matrix_approximation (dense_completion π hπ X) ι b P G H hP

end
end ComplexityTwo.Bridge
