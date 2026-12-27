module

public import KorasRussell.Cylinders.Separated.Form
public import KorasRussell.Cylinders.Separated.Pair
public import KorasRussell.Cylinders.Linear.PrimePersistence
public import Mathlib.Algebra.Squarefree.Basic

/-!
# Norms of factors on ordinary fibres

All liftable norms can be cleared by a power of the slope. A nonunit
factor of the image of f therefore has norm divisible by that entire
image, provided the image stays relatively prime to the remaining slope.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]
variable {ρ : T[X] →ₐ[k] N} {a b f c : T} {P : T[X]}

theorem squarefree_of_derivative {B : Type*} [CommRing B] [Algebra k B]
    {D : Derivation k B B} {u : B} (h : IsRelPrime u (D u)) : Squarefree u := by
  intro r hr
  obtain ⟨v,hv⟩ := hr
  apply h (show r ∣ u by rw [hv]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  rw [hv, D.leibniz, D.leibniz r r]
  simp only [smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) _)

theorem fibre_squarefree {x u : T[X]} (D : Derivation k T[X] T[X]) (hD : D x = 0)
    (h : Ordinary ρ x) (hc : IsRelPrime (ρ u) (ρ (D u))) : Squarefree (ρ u) := by
  have hh (t : T[X]) (ht : ρ t = 0) : ρ (D t) = 0 := by
    obtain ⟨v,rfl⟩ := (h.kernel t).mp ht
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul, map_mul,
      (h.kernel x).mpr (dvd_refl _), zero_mul]
  let E := Derivation.liftOfSurjective h.surjective (d := D) hh
  apply squarefree_of_derivative (D := E)
  rwa [show E (ρ u) = ρ (D u) from Derivation.liftOfSurjective_apply h.surjective hh u]

variable [IsDomain T] [IsDomain N]

theorem norm_factorization (hm : P.Monic) (hp : 0 < P.natDegree)
    (h : Ordinary ρ (form a b P)) {U V : T[X]} {t : T}
    (huv : ρ U * ρ V = coeffMap ρ t) :
    coeffMap ρ t ^ P.natDegree = ρ (normP P U) * ρ (normP P V) := by
  have he : ρ.toRingHom (C t) = ρ.toRingHom (U*V) := by
    rw [map_mul]; exact huv.symm
  have hh := norm_of_equal hm hp (fixed_input P a b) (ρ := ρ.toRingHom) h.kernel he
  rw [normP_C hm hp, map_pow, normP_mul hm hp, map_mul] at hh
  exact hh

variable [UniqueFactorizationMonoid T] [UniqueFactorizationMonoid N]

theorem norm_divisibility {r : ℕ} (hm : P.Monic) (hp : 0 < P.natDegree)
    (ha : a ≠ 0) (h : Ordinary ρ (form a b P))
    (hf : Prime f) (hac : a = f^r*c) (hc : IsRelPrime (coeffMap ρ f) (coeffMap ρ c))
    {U : T[X]} (hU : ¬ IsUnit (ρ U)) (hd : ρ U ∣ coeffMap ρ f) :
    coeffMap ρ f ∣ ρ (normP P U) := by
  obtain ⟨v,hv⟩ := hd
  obtain ⟨V,rfl⟩ := h.surjective v
  have h₁ := norm_factorization hm hp h hv.symm
  have h₂ := clear_parameter h.kernel (normP_inParameter hm hp U)
  have h₃ := clear_parameter h.kernel (normP_inParameter hm hp V)
  have ht := cleared_factor (coeffMap ρ).toRingHom (coeff_injective hp ha h.kernel)
    hf ha hac hc h₁ h₂ h₃
  exact ht.resolve_left (fun hu => hU (isUnit_of_dvd_unit
    (_root_.map_dvd ρ (dvd_normP hm hp U)) hu))

theorem component_divisibility {r : ℕ} (hm : P.Monic) (hp : 0 < P.natDegree)
    (ha : a ≠ 0) (h : Ordinary ρ (form a b P))
    (hf : Prime f) (hac : a = f^r*c) (hc : IsRelPrime (coeffMap ρ f) (coeffMap ρ c))
    (hs : Squarefree (coeffMap ρ f)) {u : N} (hu : ¬ IsUnit u) (hd : u ∣ coeffMap ρ f)
    {t : T} (ht : u ∣ coeffMap ρ t) : coeffMap ρ f ∣ coeffMap ρ t := by
  obtain ⟨U, rfl⟩ := h.surjective u
  obtain ⟨v,hv⟩ := ht
  obtain ⟨V, rfl⟩ := h.surjective v
  have h₁ := norm_factorization hm hp h hv.symm
  apply (hs.dvd_pow_iff_dvd hp.ne').mp
  rw [h₁]
  exact dvd_mul_of_dvd_left (norm_divisibility hm hp ha h hf hac hc hu hd) _

end KorasRussell.Cylinders.Separated
