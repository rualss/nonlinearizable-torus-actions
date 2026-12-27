module

public import KorasRussell.RelativeCancellation.Homogeneous.OpenDegree
public import KorasRussell.RelativeCancellation.Homogeneous.InitialPolynomial

/-!
# Normalizing the open coordinate by its initial form

We first strip off the low-weight terms that belong to the localized base.
A comparison of initial polynomials then gives an affine change with slope
invertible off uv and initial form (uv)^N S.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

variable {k B O ι : Type*} [CommRing k] [CommRing B] [IsDomain B] [CommRing O]
    [IsDomain O] [Algebra ℚ O] [Algebra k B] [Algebra k O]
    {u v s c t τ : B} {d₁ d₂ d i N : ℕ} {ρ : Scaling k B}

omit [IsDomain B] in
theorem affine_eval {A : Subalgebra k B} (x : B) (p : Polynomial A) (hp : p.natDegree = 1) :
    aeval x p = (p.coeff 1 : B) * x + p.coeff 0 := by
  conv => lhs; rw [p.as_sum_range_C_mul_X_pow, hp]
  simp only [Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, pow_zero, pow_one, mul_one]
  rw [add_comm,map_add,map_mul,aeval_C,aeval_X,aeval_C]
  rfl

theorem affine_start (θ : ChartView k u v s O ι) (hρ : ρ.Graded)
    (hu : ρ.Pure u d₁) (hv : ρ.Pure v d₂)
    (hf : u*v ≠ 0) (hs : s ∉ saturatedBase k u v)
    (hc : ρ.Starts c d s) (ht : ρ.Starts t i τ) (hτ : τ ∉ saturatedBase k u v)
    (he : (u*v)^N*c ∈ enlarged k u v t) :
    ∃ a ∈ base k u v, ∃ b ∈ base k u v,
      ρ.Starts (a*t+b) ((d₁+d₂)*N+d) ((u*v)^N*s) ∧
      generatedAway k u v t ≤ generatedAway k u v (a*t+b) := by
  have hs₀ : s ≠ 0 := fun h => hs (h.symm ▸ (saturatedBase k u v).zero_mem)
  have hn := mul_ne_zero (pow_ne_zero N hf) hs₀
  have hh := ((hu.mul hv).pow N).starts.mul hc
  obtain ⟨P,hP⟩ := polynomial_over he
  rw [← hP] at hh
  have hp : P ≠ 0 := by
    intro hz
    have hz' := hh.top
    rw [hz, map_zero, map_zero, coeff_zero] at hz'
    exact hn hz'.symm
  obtain ⟨n,Q,hQ,hq,hcoeff⟩ := Scaling.initial_polynomial hρ hu hv ht P hp
  have hne := (map_ne_zero_iff _ (transcendental_iff_injective.mp (θ.transcendental hτ))).mpr hQ
  obtain ⟨hd,heq⟩ := hq.leading_eq hh hne hn
  have hlin := θ.degree_one hf heq
  rw [affine_eval τ Q hlin] at heq
  let a := (Q.coeff 1 : B)
  let b := (Q.coeff 0 : B)
  have ha : a ∈ base k u v := (Q.coeff 1).property
  have hb : b ∈ base k u v := (Q.coeff 0).property
  have hinv := θ.slope ha hb heq
  have ha' : Q.coeff 1 ≠ 0 := by
    rw [← hlin]
    exact leadingCoeff_ne_zero.mpr hQ
  obtain ⟨j,hj,hpa⟩ := hcoeff 1 ha'
  rw [mul_one] at hj
  have hpb : ρ.Pure b n := by
    by_cases hz : Q.coeff 0 = 0
    · change ρ.Pure (Q.coeff 0 : B) n
      rw [hz, Subalgebra.coe_zero]
      exact ρ.pure_zero _
    obtain ⟨j₀,hj₀,hh⟩ := hcoeff 0 hz
    rw [mul_zero,add_zero] at hj₀
    exact hj₀ ▸ hh
  have hstart := hpa.starts.mul ht
  rw [hj] at hstart
  have hstart' := hstart.add hpb.starts
  change ρ.Starts (a*t+b) n ((Q.coeff 1 : B)*τ + Q.coeff 0) at hstart'
  rw [hd, heq] at hstart'
  exact ⟨a,ha,b,hb,hstart',generated_affine hb rfl hinv⟩

theorem normalized_generator (θ : ChartView k u v s O ι) (hρ : ρ.Graded)
    (hu : ρ.Pure u d₁) (hv : ρ.Pure v d₂) (hs : ρ.Pure s d) (hd : d < d₁+d₂)
    (hf : u*v ≠ 0) (A : Subalgebra k B) (hA : saturatedBase k u v ≤ A)
    (hc : c ∈ A) (hc' : u*v ∣ c-s)
    (ht : t ∈ A) (hgen : A ≤ generatedAway k u v t) :
    ∃ w ∈ A, ∃ N : ℕ, ρ.Starts w ((d₁+d₂)*N+d) ((u*v)^N*s) ∧
      A ≤ generatedAway k u v w := by
  have hs₀ := θ.slice_outside hf
  have he := Scaling.congruent_starts hs hu hv hd hc'
  have ht' : t ∉ saturatedBase k u v := by
    intro ht'
    have hle : generatedAway k u v t ≤ saturatedBase k u v :=
      saturation_le (enlarged_le (base_le_saturated _ _ _) ht')
    apply hs₀
    exact he.top ▸ Scaling.saturation_coeff hu hv (hle (hgen hc)) d
  obtain ⟨b,hb,i,τ,hτ,hst⟩ := Scaling.peel hρ ht'
  have hsub := hgen.trans (generated_sub hb)
  obtain ⟨N,hN⟩ := hsub hc
  obtain ⟨a,ha,b',hb',hw,hgen'⟩ := affine_start θ hρ hu hv hf hs₀ he hst hτ hN
  have hr := (base_le_saturated k u v).trans hA
  have hm := A.add_mem (A.mul_mem (hr ha) (A.sub_mem ht (hA hb))) (hr hb')
  exact ⟨_,hm,N,hw,hsub.trans hgen'⟩

end KorasRussell.Relative.Homogeneous
