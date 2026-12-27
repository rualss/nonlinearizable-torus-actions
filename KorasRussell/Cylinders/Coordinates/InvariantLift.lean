module

public import KorasRussell.Derivations.Restriction
public import KorasRussell.Derivations.Flow

/-!
# Lifting invariants along an invariant principal fibre

If a divisor of an invariant survives in a domain quotient, it is
invariant there. When the denominator of a local slice survives,
one can lift a multiple of this divisor to an invariant upstairs.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.LND

namespace KorasRussell.Cylinders.Coordinates

variable {k A R : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
variable [CommRing R] [Algebra k R]
variable {D : Derivation k A A} {s f x : A} {π : A →ₐ[k] R}

theorem lift_multiple (hn : LocallyNilpotent D) (hs : D (D s) = 0) (hf : D f = 0)
    (hx : f ∣ D x) :
    ∃ (n : ℕ) (u : A), D u = 0 ∧ f ∣ D s ^ n * x - u := by
  obtain ⟨v,hv⟩ := hx
  obtain ⟨m,hm⟩ := hn v
  obtain ⟨p,hp⟩ := clearSlice hs hm
  obtain ⟨P,rfl⟩ := derivative_surjective k ↥(constants D) p
  refine ⟨m+1, D s ^ (m+1)*x - f*aeval s P, ?_, ?_⟩
  · rw [map_sub, D.leibniz, D.leibniz_pow, hs, smul_zero, smul_zero, smul_zero,
      add_zero, D.leibniz, hf, smul_zero, add_zero, on_poly, hp, hv, smul_eq_mul, smul_eq_mul,
      pow_succ]
    ring
  · rw [sub_sub_cancel]
    exact dvd_mul_right _ _

theorem divisor_lifts [IsDomain R]
    (hn : LocallyNilpotent D) (hs : D (D s) = 0) (hf : D f = 0) (hx : D x = 0)
    (hp : Function.Surjective π) (hk : ∀ a, π a = 0 ↔ f ∣ a)
    (hps : π (D s) ≠ 0) (hpx : π x ≠ 0) {r : R} (hr : r ∣ π x) :
    ∃ b u : A, D b = 0 ∧ D u = 0 ∧ π b ≠ 0 ∧ π b * r = π u := by
  have hh (t : A) (ht : π t = 0) : π (D t) = 0 := by
    obtain ⟨a,rfl⟩ := (hk t).mp ht
    rw [D.leibniz, hf, smul_zero, add_zero, smul_eq_mul, map_mul, (hk _).mpr (dvd_refl _), zero_mul]
  let E := Derivation.liftOfSurjective hp (d := D) hh
  have he : Function.Semiconj π D E := fun a => (Derivation.liftOfSurjective_apply hp hh a).symm
  have hnE : LocallyNilpotent E := by
    rintro y
    obtain ⟨a,rfl⟩ := hp y
    obtain ⟨m,hm⟩ := hn a
    exact ⟨m, by rw [← he.iterate_right m _, hm, map_zero]⟩
  obtain ⟨v,hv⟩ := hr
  have hu : E (r*v) = 0 := by rw [← hv, ← he _, hx, map_zero]
  have hr' : E r = 0 := ((factorialClosure E hnE r v (hv ▸ hpx)).mp hu).1
  obtain ⟨y,rfl⟩ := hp r
  obtain ⟨n,u,hd,hq⟩ := lift_multiple hn hs hf ((hk _).mp ((he y).trans hr'))
  refine ⟨D s^n,u,?_,hd,by rw [map_pow]; exact pow_ne_zero _ hps, ?_⟩
  · rw [D.leibniz_pow, hs, smul_zero, smul_zero]
  · rwa [← map_mul, ← sub_eq_zero, ← map_sub, hk]

end KorasRussell.Cylinders.Coordinates
