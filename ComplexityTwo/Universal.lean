module

public import ComplexityTwo.Compare
public import Mathlib.Algebra.MvPolynomial.Variables

/-!
The actual polynomial matrix needed in §§6–7.
K is any domain with a square root of -1. The target B can have zero divisors.
For the paper take α=x^(d-1), δ=x^2 α, and B the punctured completion.
-/
@[expose] public section

namespace ComplexityTwo.Rows
noncomputable section
open MvPolynomial

variable {K B : Type*} [CommRing K] [CommRing B]
variable {p q i j : ℕ}

/-- Make the finite set of variables explicit by taking the union of the
supports of all four entries of a matrix. -/
theorem finite_variables (ι : K →+* B) (P : SL (MvPolynomial B K)) :
    ∃ (n : ℕ) (b : Fin n → B) (Q : SL (MvPolynomial (Fin n) K)),
      sl (eval₂Hom ι b) Q = sl (eval₂Hom ι id) P := by
  classical
  let T := (Finset.univ : Finset (Fin 2 × Fin 2)).biUnion fun a => (P a.1 a.2).vars
  let n := Fintype.card T
  let e := Fintype.equivFin T
  let b : Fin n → B := fun a => (e.symm a).val
  let g : B → MvPolynomial (Fin n) K := fun a => if h : a ∈ T then X (e ⟨a,h⟩) else 0
  refine ⟨n, b, sl (eval₂Hom C g) P, ?_⟩
  ext j k
  change eval₂ ι b (eval₂ C g (P j k)) = eval₂ ι id (P j k)
  rw [← eval₂_assoc]
  apply eval₂_congr
  intro a c h₁ h₂
  have ha : a ∈ (P j k).vars := (mem_vars_iff_mem_support _).mpr
    ⟨c, Finsupp.mem_support_iff.mpr h₂, h₁⟩
  have ht : a ∈ T := Finset.mem_biUnion.mpr ⟨(j,k), Finset.mem_univ _, ha⟩
  simp [g, ht, b]

theorem monomial_id (hij : q*i = p*j+1) (z t : B) :
    (z^i*t^j)^q = z*(z^p*t^q)^j ∧ t*(z^i*t^j)^p = (z^p*t^q)^i := by
  constructor
  · rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm i q, hij, pow_succ, Nat.mul_comm j q]
    ring
  · rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      hij, pow_succ, Nat.mul_comm j p, Nat.mul_comm i p]
    ring

/-- The four divisibilities replacing every congruence in the comparison. -/
theorem model_congruences (hp : p ≠ 0) (hq : q ≠ 0) (hij : q*i = p*j+1)
    {x y w z t α : B} (h : x + w*t^q + y*z^p + w*y*x*α = 0) (r : B) :
    let U := t^q + x*α*y
    let V := z^p + x*α*w
    let L := 1 + α*w*y
    let δ := x^2*α
    let a := r*(z^i*t^j)
    let κ := r^q*δ^j
    let τ := r^p*δ^i
    U*V = z^p*t^q - δ ∧
    (U ∣ a^q - κ*z) ∧ (U ∣ t*a^p - τ) ∧ (z ∣ U*L - t^q) ∧ (t ∣ U*z^p + δ*L) := by
  intro U V L δ a κ τ
  have huv : U*V = z^p*t^q - δ := by
    dsimp only [U,V,δ]
    linear_combination x*α*h
  have hm (n : ℕ) : U ∣ (z^p*t^q)^n - δ^n :=
    dvd_trans ⟨V, huv.symm⟩ (sub_dvd_pow_sub_pow (z^p*t^q) δ n)
  obtain ⟨he,hf⟩ := monomial_id hij z t
  refine ⟨huv, ?_, ?_, ?_, ?_⟩
  · dsimp only [a,κ]
    rw [mul_pow, he]
    obtain ⟨b,hb⟩ := hm j
    exact ⟨r^q*z*b, by linear_combination r^q*z*hb⟩
  · dsimp only [a,τ]
    rw [mul_pow, mul_left_comm, hf]
    obtain ⟨b,hb⟩ := hm i
    exact ⟨r^p*b, by linear_combination r^p*hb⟩
  · have heq : U*L - t^q = z^p*(-α*y^2) := by
      dsimp only [U,L]
      linear_combination α*y*h
    rw [heq]
    exact (dvd_pow_self z hp).mul_right _
  · have heq : U*z^p+δ*L = t^q*(z^p-x*α*w) := by
      dsimp only [U,δ,L]
      linear_combination x*α*h
    rw [heq]
    exact (dvd_pow_self t hq).mul_right _

theorem model_coprime (hp : p ≠ 0) (hq : q ≠ 0)
    {x y w z t α : B} (h : x + w*t^q + y*z^p + w*y*x*α = 0)
    (hx : IsUnit x) (hL : IsUnit (1 + α*w*y)) : IsCoprime z t := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp (hx.mul hL)
  obtain ⟨a,ha⟩ := dvd_pow_self z hp
  obtain ⟨b,hb⟩ := dvd_pow_self t hq
  rw [ha,hb] at h
  exact ⟨-v*y*a,-v*w*b, by linear_combination hv - v*h⟩

variable [IsDomain K] [Nontrivial B]

/-- End-to-end change of matrices, with a determinant-one identity over
a free polynomial ring. The coefficients in the target can be arbitrary
square units, accounting also for the unscaled target in §13. -/
theorem universal_change (ι : K →+* B) {I : K} (hI : I^2 = -1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hij : q*i = p*j+1)
    {x y w z t α r ρ κ τ l k u v c : B}
    (h : x + w*t^q + y*z^p + w*y*x*α = 0)
    (hx : IsUnit x) (hα : IsUnit α) (hr : IsUnit r)
    (hl : 1 + α*w*y = l^2) (hul : IsUnit l) (hu : IsUnit u) (hv : IsUnit v)
    (hκ : κ = r^q*(x^2*α)^j) (hτ : τ = r^p*(x^2*α)^i)
    (hρ : κ*ρ = 1) (hk : κ*τ*(x^2*α) = k^2) (hcu : IsUnit c)
    (G H : SL B)
    (hg₁ : G 0 0 = r*(z^i*t^j)) (hg₂ : G 0 1 = ρ*(t^q+x*α*y)*c^2)
    (hh₁ : H 0 0 = z*u^2) (hh₂ : H 0 1 = t*v^2) :
    ∃ (n : ℕ) (b : Fin n → B) (P : SL (MvPolynomial (Fin n) K)),
      G * sl (eval₂Hom ι b) P = H := by
  let f := eval₂Hom ι (id : B → B)
  have hf : Function.Surjective f := fun a => ⟨X a, eval₂Hom_X' ι id a⟩
  have hI' : (C I : MvPolynomial B K)^2 = -1 := by rw [← map_pow, hI, map_neg, map_one]
  have hδ := (hx.pow 2).mul hα
  have hL : IsUnit (1 + α*w*y) := by rw [hl]; exact hul.pow 2
  have ht : IsUnit τ := by rw [hτ]; exact (hr.pow p).mul (hδ.pow i)
  have hc := model_coprime hp hq h hx hL
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := model_congruences hp hq hij h r
  rw [← hκ] at h₁
  rw [← hτ] at h₂
  have he := compare_rows f hf hI' hp hq hij hρ ht hδ hL hl hk h₁ h₂ h₃ h₄ hc
  have eq : projection f G = projection f H := by
    have e := projection_elementary f hf
    obtain ⟨s,hs⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨m,hm⟩ := isUnit_iff_exists_inv.mp hv
    have hc' : IsCoprime (z*u^2) t := hc.mul_left
      (show IsCoprime u t from ⟨s,0,by simpa [mul_comm] using hs⟩).pow_left
    obtain ⟨n,hn⟩ := isUnit_iff_exists_inv.mp hcu
    have hcG := G.isCoprime_row 0
    rw [hg₁, hg₂] at hcG
    rw [← row_eval _ e G, ← row_eval _ e H, hg₁, hg₂, hh₁, hh₂,
        square_right _ e hcG.of_mul_right_left hn, square_right _ e hc' hm, square_left _ e hc hs, he]
  obtain ⟨P,hP⟩ := lift_of_projection_eq f eq
  obtain ⟨n,b,Q,hQ⟩ := finite_variables ι P
  exact ⟨n,b,Q,by rw [hQ]; exact hP⟩

/-- The standard choice in §6 always meets the scalar condition. -/
theorem series_change (ι : K →+* B) {I : K} (hI : I^2 = -1)
    (hp : p ≠ 0) (hq : q ≠ 0) (hij : q*i = p*j+1)
    {x y w z t α ρ l u v : B}
    (h : x + w*t^q + y*z^p + w*y*x*α = 0)
    (hx : IsUnit x) (hα : IsUnit α)
    (hl : 1 + α*w*y = l^2) (hul : IsUnit l) (hu : IsUnit u) (hv : IsUnit v)
    (G H : SL B)
    (hh₁ : H 0 0 = z*u^2) (hh₂ : H 0 1 = t*v^2) :
    let δ := x^2*α
    let r := δ^(i+j+1)
    r^q*δ^j*ρ = 1 → G 0 0 = r*(z^i*t^j) → G 0 1 = ρ*(t^q+x*α*y) →
    ∃ (n : ℕ) (b : Fin n → B) (P : SL (MvPolynomial (Fin n) K)),
      G * sl (eval₂Hom ι b) P = H := by
  intro δ r hρ hg₁ hg₂
  obtain ⟨k,hk⟩ := scalar_square hij δ
  have hr : IsUnit r := ((hx.pow 2).mul hα).pow _
  exact universal_change ι hI hp hq hij h hx hα hr hl hul hu hv rfl rfl hρ hk (isUnit_one (M := B))
    G H hg₁ (by simpa using hg₂) hh₁ hh₂

/-- The unscaled source for the specific model of §13. -/
theorem basic_change (ι : K →+* B) {I : K} (hI : I^2 = -1)
    {x y w z t l u v : B}
    (h : x + w*t^3 + y*z^2 + w*y*x^5 = 0)
    (hx : IsUnit x) (hl : 1 + x^4*w*y = l^2) (hul : IsUnit l)
    (hu : IsUnit u) (hv : IsUnit v) (G H : SL B)
    (hg₁ : G 0 0 = z*t) (hg₂ : G 0 1 = t^3+x^5*y)
    (hh₁ : H 0 0 = z*u^2) (hh₂ : H 0 1 = t*v^2) :
    ∃ (n : ℕ) (b : Fin n → B) (P : SL (MvPolynomial (Fin n) K)),
      G * sl (eval₂Hom ι b) P = H := by
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hx
  apply universal_change ι hI (p:=2) (q:=3) (i:=1) (j:=1) (r:=1) (ρ:=a^6)
    (κ:=x^6) (τ:=x^6) (k:=x^9) (by decide) (by decide) (by decide)
    _ hx (hx.pow 4) isUnit_one hl hul hu hv _ _ _ _ (hx.pow 3) G H _ _ hh₁ hh₂
  · linear_combination h
  · ring
  · ring
  · rw [← mul_pow, ha, one_pow]
  · ring
  · simpa using hg₁
  · rw [hg₂, show a^6 * (t^3+x*x^4*y) * (x^3)^2 = (x*a)^6*(t^3+x^5*y) by ring, ha,
      one_pow, one_mul]

end
end ComplexityTwo.Rows
