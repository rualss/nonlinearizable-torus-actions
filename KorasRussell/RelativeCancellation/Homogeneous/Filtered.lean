module

public import KorasRussell.RelativeCancellation.Homogeneous.Initial

/-!
# Saturation for an endomorphism with identity initial terms

For any homogeneous element fixed by the endomorphism, divisibility of
an image implies divisibility of its preimage. This follows by stripping
off the finitely many homogeneous components in increasing order.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous.Scaling

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- Every homogeneous component maps to itself plus terms of higher weight. -/
def Filtered (ρ : Scaling k B) (φ : B →ₐ[k] B) : Prop :=
  ∀ p d, ρ.Starts (φ ((ρ.map p).coeff d)) d ((ρ.map p).coeff d)

variable {ρ : Scaling k B} {φ : B →ₐ[k] B}

theorem filtered_of_generators (s : Set B) (hgen : Algebra.adjoin k s = ⊤)
    (h : ∀ b ∈ s, ∃ d : ℕ, ρ.Pure b d ∧ ρ.Starts (φ b) d b) :
    ρ.Filtered φ := by
  intro p
  have hp : p ∈ Algebra.adjoin k s := by rw [hgen]; exact Algebra.mem_top
  induction hp using Algebra.adjoin_induction with
  | mem b hb =>
    obtain ⟨d,hb,hb'⟩ := h b hb
    intro i
    rw [hb.coeff]
    split
    · next he => exact he.symm ▸ hb'
    · rw [map_zero]; exact ρ.starts_zero _
  | algebraMap a =>
    intro i
    rw [(ρ.pure_scalar a).coeff]
    split
    · next he =>
      rw [φ.commutes, he]
      exact (ρ.pure_scalar a).starts
    · rw [map_zero]; exact ρ.starts_zero _
  | add p q _ _ hp hq =>
    intro d
    rw [map_add, coeff_add, map_add]
    exact (hp d).add (hq d)
  | mul p q _ _ hp hq =>
    intro d
    rw [map_mul, coeff_mul, map_sum]
    apply Starts.sum
    intro i hi
    rw [map_mul]
    exact (Finset.mem_antidiagonal.mp hi) ▸ (hp i.1).mul (hq i.2)

variable {f : B} {d : ℕ}

theorem Pure.dvd_coeff (hf : ρ.Pure f d) {b : B} (h : f ∣ b) (i : ℕ) :
    f ∣ (ρ.map b).coeff i := by
  have hh := _root_.map_dvd ρ.map h
  rw [hf] at hh
  exact (C_dvd_iff_dvd_coeff _ _).mp ((dvd_mul_left _ _).trans hh) i

theorem dvd_sum_of_leading (hf : ρ.Pure f d) (he : φ f = f)
    (p : ℕ → B) (hp : ∀ i, ρ.Starts (φ (p i)) i (p i))
    (I : Finset ℕ) (h : f ∣ φ (∑ i ∈ I, p i)) : f ∣ ∑ i ∈ I, p i := by
  induction I using Finset.induction_on_min with
  | empty => rw [Finset.sum_empty]; exact dvd_zero _
  | insert j I hj ih =>
    have hn : j ∉ I := fun h => (hj j h).false
    rw [Finset.sum_insert hn, map_add] at h
    have hh := hf.dvd_coeff h j
    have h₀ : (ρ.map (φ (∑ i ∈ I, p i))).coeff j = 0 := by
      rw [map_sum, map_sum, ← lcoeff_apply, map_sum]
      exact Finset.sum_eq_zero fun i hi => (hp i).lower (hj i hi)
    rw [map_add, coeff_add, (hp j).top, h₀, add_zero] at hh
    have hd := _root_.map_dvd φ hh
    rw [he] at hd
    rw [Finset.sum_insert hn]
    exact dvd_add hh (ih ((dvd_add_right hd).mp h))

theorem Filtered.dvd (hφ : ρ.Filtered φ) (hf : ρ.Pure f d) (he : φ f = f)
    {p : B} (h : f ∣ φ p) : f ∣ p := by
  have hh := dvd_sum_of_leading hf he (fun i => (ρ.map p).coeff i)
    (hφ p) (ρ.map p).support
  rw [ρ.components] at hh
  exact hh h

theorem Filtered.injective (hφ : ρ.Filtered φ) : Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  exact zero_dvd_iff.mp (hφ.dvd (ρ.pure_zero 0) (map_zero φ) (zero_dvd_iff.mpr hp))

end KorasRussell.Relative.Homogeneous.Scaling
