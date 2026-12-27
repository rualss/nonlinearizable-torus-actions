module

public import KorasRussell.Basic.CoordinateRing
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.Regular.Basic

/-!
# Cancellation in a hypersurface ring

For a prime element of a domain, regularity modulo an equation follows
as soon as the equation is nonzero modulo the prime. Evaluation at
`(0,0,1,0)` gives both distinguished coordinates at once.
-/
public section

open MvPolynomial
namespace KorasRussell

theorem regular_mod_equation {R : Type*} [CommRing R] [IsDomain R]
    {a f : R} (ha : Prime a) (hf : ¬ a ∣ f) :
    IsRegular (Ideal.Quotient.mk (Ideal.span {f}) a) := by
  apply (Commute.isRegular_iff (fun _ => mul_comm _ _)).mpr
  intro b c h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  dsimp only at h
  rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub, Ideal.mem_span_singleton] at h
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
  obtain ⟨s, hs⟩ := h
  obtain ⟨w, hw⟩ := (ha.dvd_or_dvd (show a ∣ f * s from ⟨b - c, hs.symm⟩)).resolve_left hf
  refine ⟨w, mul_left_cancel₀ ha.ne_zero ?_⟩
  rw [hs, hw, mul_left_comm]

namespace KR

variable (k : Type*) [CommRing k] [IsDomain k] (p q d : ℕ)

private theorem regular_at (hq : 0 < q) (i : Fin 4)
    (hi : (![0, 0, 1, 0] : Fin 4 → k) i = 0) : IsRegular (proj k p q d (X i)) := by
  refine regular_mod_equation MvPolynomial.prime_X ?_
  rintro ⟨u, hu⟩
  have h := congrArg (aeval (![0, 0, 1, 0] : Fin 4 → k)) hu
  simp [equation, hi, zero_pow hq.ne'] at h

theorem x_regular_of_pos (hq : 0 < q) : IsRegular (x k p q d) :=
  regular_at k p q d hq 0 rfl

theorem t_regular_of_pos (hq : 0 < q) : IsRegular (t k p q d) :=
  regular_at k p q d hq 3 rfl

theorem x_regular (_hp : 0 < p) (hq : 0 < q) (_hd : 0 < d) :
    IsRegular (x k p q d) := x_regular_of_pos k p q d hq

theorem t_regular (_hp : 0 < p) (hq : 0 < q) (_hd : 0 < d) :
    IsRegular (t k p q d) := t_regular_of_pos k p q d hq

end KR
end KorasRussell
