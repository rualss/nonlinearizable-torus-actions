module

public import KorasRussell.Cylinders.Linear.SpecialMap
public import KorasRussell.CyclicCovers.Specialization
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Data of normalization and of the regular fibres

The exceptional map need not be onto. A conductor power and the gap in
order one are the only properties of its image required below.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

variable {k A B N : Type*} [Field k] [CommRing A] [CommRing B] [CommRing N]
variable [Algebra k A] [Algebra k B] [Algebra k N]

/-- A special fibre in a factorial ambient algebra, with a principal conductor bound. -/
structure Exceptional (ρ : A →ₐ[k] N) (x : A) (l : N) : Prop where
  kernel : ∀ a, ρ a = 0 ↔ x ∣ a
  prime : Prime l
  gap : ∀ a u, ρ a = l*u → l ∣ u
  conductor : ∃ n : ℕ, ∀ u, ∃ a, ρ a = l^n*u
  units : ∀ u : N, IsUnit u → ∃ c : k, algebraMap k N c = u

/-- A presentation of each ordinary fibre. -/
structure Ordinary (ρ : A →ₐ[k] N) (x : A) : Prop where
  kernel : ∀ a, ρ a = 0 ↔ x ∣ a
  surjective : Function.Surjective ρ
  units : ∀ u : N, IsUnit u → ∃ c : k, algebraMap k N c = u

variable {ρ : A →ₐ[k] N} {x : A} {l : N}

private theorem map_kernel (h : ∀ a, ρ a = 0 ↔ x ∣ a)
    (φ : A ≃ₐ[k] B) (b : B) : ρ (φ.symm b) = 0 ↔ φ x ∣ b := by
  rw [h]
  constructor
  · intro hb
    simpa only [AlgEquiv.apply_symm_apply] using _root_.map_dvd φ hb
  · intro hb
    simpa only [AlgEquiv.symm_apply_apply] using _root_.map_dvd φ.symm hb

theorem Exceptional.change (h : Exceptional ρ x l) (φ : A ≃ₐ[k] B) :
    Exceptional (ρ.comp φ.symm.toAlgHom) (φ x) l := by
  refine ⟨map_kernel h.kernel φ, h.prime, fun b => h.gap (φ.symm b), ?_, h.units⟩
  obtain ⟨n, hn⟩ := h.conductor
  refine ⟨n, fun u => ?_⟩
  obtain ⟨a, ha⟩ := hn u
  exact ⟨φ a, by simpa using ha⟩

theorem Ordinary.change (h : Ordinary ρ x) (φ : A ≃ₐ[k] B) :
    Ordinary (ρ.comp φ.symm.toAlgHom) (φ x) :=
  ⟨map_kernel h.kernel φ, h.surjective.comp φ.symm.surjective, h.units⟩

theorem space_units (u : Space k) (hu : IsUnit u) : ∃ c : k, algebraMap k _ c = u := by
  obtain ⟨v, hv, rfl⟩ := Polynomial.isUnit_iff.mp hu
  obtain ⟨c, _, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hv
  exact ⟨c, rfl⟩

private theorem extended_gap (h : ∀ a u, ρ a = l*u → l ∣ u)
    (f : A[X]) (g : N[X]) (hfg : mapAlgHom ρ f = C l * g) : C l ∣ g := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  apply h (f.coeff i)
  change ρ.toRingHom (f.coeff i) = _
  rw [← coeff_map, ← coeff_C_mul]
  exact congrArg (fun y : N[X] => y.coeff i) hfg

private theorem extended_conductor {n : ℕ} (h : ∀ u, ∃ a, ρ a = l^n*u) (g : N[X]) :
    ∃ f : A[X], mapAlgHom ρ f = (C l)^n*g := by
  induction g using Polynomial.induction_on' with
  | add g h hg hh =>
    obtain ⟨f,hf⟩ := hg
    obtain ⟨s,hs⟩ := hh
    exact ⟨f+s, by rw [map_add, hf, hs, mul_add]⟩
  | monomial m c =>
    obtain ⟨a, ha⟩ := h c
    refine ⟨C a * X^m, ?_⟩
    rw [coe_mapAlgHom, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X,
      AlgHom.coe_toRingHom, ha, map_mul, map_pow, mul_assoc, C_mul_X_pow_eq_monomial]

theorem Exceptional.polynomial {ρ : A →ₐ[k] Plane k} {l : Plane k} (h : Exceptional ρ x l) :
    Exceptional (mapAlgHom ρ) (C x) (C l) := by
  refine ⟨PolynomialCover.map_eq_zero_iff_C_dvd ρ.toRingHom x h.kernel,
    prime_C_iff.mpr h.prime, extended_gap h.gap, ?_, space_units⟩
  obtain ⟨n, hn⟩ := h.conductor
  exact ⟨n, extended_conductor hn⟩

theorem Ordinary.polynomial {ρ : A →ₐ[k] Plane k} (h : Ordinary ρ x) :
    Ordinary (mapAlgHom ρ) (C x) :=
  ⟨PolynomialCover.map_eq_zero_iff_C_dvd ρ.toRingHom x h.kernel,
    Polynomial.map_surjective ρ.toRingHom h.surjective, space_units⟩

end KorasRussell.Cylinders.Linear
