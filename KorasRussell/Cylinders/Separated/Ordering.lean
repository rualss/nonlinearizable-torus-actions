module

public import KorasRussell.Cylinders.Separated.Presentation

/-!
# Interchanging the two cusp exponents

Swapping z and t preserves the marked x and induces an equivalence
on the entire polynomial extension.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

universe u

namespace Reflection

variable (k : Type u) [CommRing k] (p q d : ℕ)

def exchange : KR k p q d →ₐ[k] KR k q p d :=
  KR.lift k p q d (KR.x k q p d) (KR.y k q p d) (KR.t k q p d) (KR.z k q p d)
    (by rw [add_right_comm, KR.rel])

theorem exchange_twice :
    (exchange k p q d).comp (exchange k q p d) = AlgHom.id k (KR k q p d) := by
  apply KR.hom_ext <;> simp only [exchange, AlgHom.comp_apply, KR.lift_x, KR.lift_y, KR.lift_z,
    KR.lift_t, AlgHom.id_apply]

def reflect : KR k p q d ≃ₐ[k] KR k q p d :=
  AlgEquiv.ofAlgHom _ _ (exchange_twice k p q d) (exchange_twice k q p d)

theorem reflect_x :
    (mapAlgEquiv (reflect k p q d)) (C (KR.x k p q d)) = C (KR.x k q p d) := by
  change (C _).map (exchange k p q d).toRingHom = _
  rw [map_C]
  exact congrArg C (KR.lift_x _ _ _ _ _ _ _ _ _)

end Reflection

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
variable {p q d : ℕ}

theorem ordered (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X]) :
    ∃ M : Presentation k T (min p q) (max p q) d, M.x = φ (C (KR.x k p q d)) := by
  rcases lt_trichotomy p q with h|h|h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨⟨hp,h,hc,hd,φ⟩,rfl⟩
  · have := hc.eq_one_of_dvd (by rw [h])
    omega
  · rw [min_eq_right h.le, max_eq_left h.le]
    refine ⟨⟨hq,h,hc.symm,hd,(mapAlgEquiv (Reflection.reflect k q p d)).trans φ⟩, ?_⟩
    rw [Presentation.x, AlgEquiv.trans_apply, Reflection.reflect_x]

end KorasRussell.Cylinders.Separated
