module

public import KorasRussell.RelativeCancellation.Homogeneous.Gauss
public import KorasRussell.RelativeCancellation.Homogeneous.Scaling
public import Mathlib.Tactic.LinearCombination

/-!
# Comparing a normalized open coordinate on two sections

The scaling parameter remains an indeterminate throughout. A polynomial
divisibility and the constant-residue lemma replace any limit argument.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous

variable {k B R : Type*} [CommRing k] [CommRing B] [CommRing R] [Algebra k B] [Algebra k R]

theorem difference_dvd {u v w t : B} (h : t ∈ Algebra.adjoin k {u,v,w})
    (φ ψ : B →ₐ[k] R) (hu : φ u = ψ u) (hv : φ v = ψ v) :
    φ w - ψ w ∣ φ t - ψ t := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · rw [hu, sub_self]; exact dvd_zero _
    · rw [hv, sub_self]; exact dvd_zero _
    · exact dvd_refl _
  | algebraMap a => rw [φ.commutes, ψ.commutes, sub_self]; exact dvd_zero _
  | add x y _ _ hx hy => rw [map_add, map_add, add_sub_add_comm]; exact dvd_add hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, show φ x*φ y - ψ x*ψ y =
      (φ x - ψ x)*φ y + ψ x*(φ y - ψ y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_right hy _)

namespace Scaling

variable {ρ : Scaling k B} {u v w t s : B} {N M d₁ d₂ d : ℕ}

def along (ρ : Scaling k B) (φ : B →ₐ[k] R) : B →ₐ[k] R[X] :=
  (mapAlgHom φ).comp ρ.map

theorem Pure.along_eq (hu : ρ.Pure u d) (φ : B →ₐ[k] R) :
    ρ.along φ u = X^d * C (φ u) := by
  change (ρ.map u).map φ.toRingHom = _
  rw [hu, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
  rfl

theorem along_one (ρ : Scaling k B) (φ : B →ₐ[k] R) (b : B) :
    eval 1 (ρ.along φ b) = φ b := by
  change eval 1 ((ρ.map b).map φ.toRingHom) = _
  rw [← map_one φ.toRingHom, eval_map_apply, ρ.eval_one]
  rfl

theorem Starts.along_eq (hw : ρ.Starts w d s) (φ : B →ₐ[k] R) :
    ∃ q : R[X], ρ.along φ w = X^d * q ∧ eval 0 q = φ s ∧ eval 1 q = φ w := by
  obtain ⟨p,hp,hs⟩ := hw
  have he : eval 1 p = w := by
    have hh := ρ.eval_one w
    rwa [hp, eval_mul, eval_pow, eval_X, one_pow, one_mul] at hh
  refine ⟨p.map φ.toRingHom, ?_, ?_, ?_⟩
  · change (ρ.map w).map φ.toRingHom = _
    rw [hp, Polynomial.map_mul, Polynomial.map_pow, map_X]
  · rw [← map_zero φ.toRingHom, eval_map_apply, hs]; rfl
  · rw [← map_one φ.toRingHom, eval_map_apply, he]; rfl

theorem compare [IsDomain R] [UniqueFactorizationMonoid R]
    {L : Type*} [CommRing L] [IsDomain L] (π : R →+* L)
    (hu : ρ.Pure u d₁) (hv : ρ.Pure v d₂) (hs : ρ.Pure s d) (hd : d < d₁ + d₂)
    (hw : ρ.Starts w ((d₁+d₂)*N+d) ((u*v)^N*s))
    (ht : u*v ∣ t-s) (hw' : (u*v)^M*t ∈ Algebra.adjoin k {u,v,w})
    (φ ψ : B →ₐ[k] R) (h₁ : φ u = ψ u) (h₂ : φ v = ψ v)
    (hp : Prime (φ (u*v))) (hk : ∀ a : R, φ (u*v) ∣ a ↔ π a = 0)
    (hne : π (φ s - ψ s) ≠ 0) :
    φ (u*v) ^ (N+1) ∣ φ (w - (u*v)^N*s) - ψ (w - (u*v)^N*s) := by
  let f := φ (u*v)
  let g := φ s - ψ s
  have he : φ (u*v) = ψ (u*v) := by rw [map_mul, map_mul, h₁, h₂]
  have hdiv := difference_dvd hw' (ρ.along φ) (ρ.along ψ)
    (by rw [hu.along_eq, hu.along_eq, h₁]) (by rw [hv.along_eq, hv.along_eq, h₂])
  obtain ⟨p, hp₁, hp₀, hp'⟩ := hw.along_eq φ
  obtain ⟨q, hq₁, hq₀, hq'⟩ := hw.along_eq ψ
  let A := p-q
  have hA : eval 0 A = f^N*g := by
    dsimp only [A, f, g]
    rw [eval_sub, hp₀, hq₀, map_mul φ _ s, map_mul ψ _ s, map_pow, map_pow, ← he, mul_sub]
  have hX : ¬X ∣ A := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero, hA]
    have hg : g ≠ 0 := fun h => hne (by change π g = 0; rw [h, map_zero])
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) hg
  obtain ⟨z, hz⟩ := ht
  let G := C g + X^(d₁+d₂-d) * C f * (ρ.along φ z - ρ.along ψ z)
  have hG : G.map π = C (π g) := by
    have hf : π f = 0 := (hk _).mp (dvd_refl _)
    simp only [G, Polynomial.map_add, Polynomial.map_mul, map_C, hf, map_zero,
      mul_zero, zero_mul, add_zero]
  have hf := hu.mul hv
  have hg : ρ.along φ t - ρ.along ψ t = X^d * G := by
    rw [sub_eq_iff_eq_add.mp hz, map_add, map_add, map_mul _ _ z, map_mul _ _ z, hf.along_eq,
      hf.along_eq, ← he, hs.along_eq, hs.along_eq]
    dsimp only [G, f, g]
    rw [map_sub, mul_add, ← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hd.le]
    ring
  have hdiv' : A ∣ C f^M * G := by
    have hh : A ∣ ρ.along φ ((u*v)^M*t) - ρ.along ψ ((u*v)^M*t) := by
      apply dvd_trans _ hdiv
      rw [hp₁, hq₁, ← mul_sub]
      exact dvd_mul_left _ _
    rw [map_mul, map_mul, map_pow, map_pow, hf.along_eq, hf.along_eq, ← he,
      ← mul_sub, hg, mul_pow] at hh
    have hh' : A ∣ X^((d₁+d₂)*M+d) * (C f^M * G) := by
      rw [pow_add, pow_mul, mul_mul_mul_comm]
      exact hh
    exact (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hX).symm.pow_right.dvd_of_dvd_mul_left hh'
  have hh := compare_factor π hp hk hdiv' hA hG hne
  rw [hA, show eval 1 A = φ w - ψ w by rw [show A = p-q from rfl,eval_sub,hp',hq']] at hh
  rw [map_sub, map_sub, map_mul φ _ s, map_mul ψ _ s, map_pow, map_pow, ← he]
  convert hh using 1
  unfold g f
  ring

end Scaling
end KorasRussell.Relative.Homogeneous
