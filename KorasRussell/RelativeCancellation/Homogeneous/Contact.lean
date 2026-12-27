module

public import KorasRussell.RelativeCancellation.Homogeneous.Secant

/-!
# Comparing transverse polynomial paths

We compare two paths over a field extension. They have the same marked
functions, the product of those functions is a nonzero scalar times the
path parameter, and the values of S at zero are distinct.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

universe u

variable {B : Type u} [CommRing B]

def Contact (k : Type u) [Field k] [Algebra k B] (u v s p : B) (N : ℕ) : Prop :=
  ∀ (L : Type u) [Field L] [Algebra k L] (φ ψ : B →ₐ[k] L[X]),
    φ u = ψ u → φ v = ψ v →
    (∃ c : L, c ≠ 0 ∧ φ (u*v) = X * C c) →
    eval 0 (φ s - ψ s) ≠ 0 → X^N ∣ φ p - ψ p

variable {k : Type u} [Field k] [Algebra k B]
variable {u v w t s p q : B} {d₁ d₂ d N M : ℕ} {ρ : Scaling k B}

theorem scaled_contact
    (hu : ρ.Pure u d₁) (hv : ρ.Pure v d₂) (hs : ρ.Pure s d) (hd : d < d₁ + d₂)
    (hw : ρ.Starts w ((d₁+d₂)*N+d) ((u*v)^N*s))
    (ht : u*v ∣ t-s) (hw' : (u*v)^M*t ∈ Algebra.adjoin k {u,v,w}) :
    Contact k u v s (w - (u*v)^N*s) (N+1) := by
  intro L hL hA φ ψ h₁ h₂ hφ hne
  obtain ⟨c, hc, h⟩ := hφ
  have hc' : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc).map C
  have hp : Prime (φ (u*v)) := by
    rw [h]
    exact (associated_mul_unit_left X _ hc').prime_iff.mpr prime_X
  have hk (a : L[X]) : φ (u*v) ∣ a ↔ evalRingHom 0 a = 0 := by
    rw [h, (associated_mul_unit_left X _ hc').dvd_iff_dvd_left, X_dvd_iff, coeff_zero_eq_eval_zero]; rfl
  have hh := Scaling.compare (evalRingHom 0) hu hv hs hd hw ht hw' φ ψ h₁ h₂ hp hk hne
  exact (pow_dvd_pow_of_dvd (show X ∣ φ (u*v) from ⟨C c, h⟩) (N+1)).trans hh

theorem agree_on_base {L : Type*} [CommRing L] [Algebra k L]
    (φ ψ : B →ₐ[k] L) (hu : φ u = ψ u) (hv : φ v = ψ v) (hp : p ∈ Algebra.adjoin k {u,v}) :
    φ p = ψ p := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  | algebraMap a => rw [φ.commutes, ψ.commutes]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

theorem Contact.step (h : Contact k u v s p (N+1)) (hbase : p - (u*v)*q ∈ Algebra.adjoin k {u,v}) :
    Contact k u v s q N := by
  intro L hL hA φ ψ h₁ h₂ hφ hne
  have hh := h L φ ψ h₁ h₂ hφ hne
  obtain ⟨c, hc, he⟩ := hφ
  have hc' : IsUnit (C c) := (isUnit_iff_ne_zero.mpr hc).map C
  have h₀ := agree_on_base φ ψ h₁ h₂ hbase
  have h₃ : φ (u*v) = ψ (u*v) := by rw [map_mul, map_mul, h₁, h₂]
  rw [map_sub, map_sub, map_mul φ _ q, map_mul ψ _ q, ← h₃, he] at h₀
  have hsub : φ p - ψ p = X * (C c * (φ q - ψ q)) := by linear_combination h₀
  rwa [hsub, pow_succ', mul_dvd_mul_iff_left X_ne_zero, hc'.dvd_mul_left] at hh

theorem Contact.at_zero (h : Contact k u v s p (N+1))
    {L : Type u} [Field L] [Algebra k L] (φ ψ : B →ₐ[k] L[X])
    (h₁ : φ u = ψ u) (h₂ : φ v = ψ v) (hφ : ∃ c : L, c ≠ 0 ∧ φ (u*v) = X * C c)
    (hne : eval 0 (φ s) ≠ eval 0 (ψ s)) : eval 0 (φ p) = eval 0 (ψ p) := by
  have hdiv := h L φ ψ h₁ h₂ hφ (by rw [eval_sub, sub_ne_zero]; exact hne)
  have he := X_dvd_iff.mp ((dvd_pow_self _ (Nat.succ_ne_zero N)).trans hdiv)
  rwa [coeff_zero_eq_eval_zero, eval_sub, sub_eq_zero] at he

end KorasRussell.Relative.Homogeneous
