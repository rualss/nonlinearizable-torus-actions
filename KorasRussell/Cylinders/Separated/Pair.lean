module

public import KorasRussell.Cylinders.Separated.Correspondence

/-!
# The two substitutions on a fibre

Start with a fibre map ρ and adjoin U with P(U)=ρ(P(w)).
The original substitution uses w, the conjugate substitution uses U.
They agree on all polynomials in P(w).
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {T R : Type*} [CommRing T] [CommRing R]

abbrev PairRing (ρ : T[X] →+* R) (P : T[X]) :=
  AdjoinRoot (relation P (ρ.comp C) (ρ P))

def left (ρ : T[X] →+* R) (P : T[X]) : T[X] →+* PairRing ρ P :=
  (AdjoinRoot.of _).comp ρ

def right (ρ : T[X] →+* R) (P : T[X]) : T[X] →+* PairRing ρ P :=
  (AdjoinRoot.mk _).comp (mapRingHom (ρ.comp C))

variable {ρ : T[X] →+* R} {P F G H : T[X]}

theorem left_apply (ρ : T[X] →+* R) (P G : T[X]) :
    left ρ P G = AdjoinRoot.of (relation P (ρ.comp C) (ρ P)) (ρ G) := rfl

theorem right_apply (ρ : T[X] →+* R) (P G : T[X]) :
    right ρ P G = AdjoinRoot.mk (relation P (ρ.comp C) (ρ P)) (G.map (ρ.comp C)) := rfl

theorem right_C (ρ : T[X] →+* R) (P : T[X]) (a : T) :
    right ρ P (C a) = left ρ P (C a) := by
  rw [right_apply, map_C, AdjoinRoot.mk_C]
  rfl

theorem right_P (ρ : T[X] →+* R) (P : T[X]) : right ρ P P = left ρ P P := by
  rw [right_apply, left_apply, ← AdjoinRoot.mk_C, ← sub_eq_zero, ← map_sub]
  exact AdjoinRoot.mk_self

theorem fixed_parameter (ρ : T[X] →+* R) (h : InParameter P H) :
    right ρ P H = left ρ P H := by
  obtain ⟨U, rfl⟩ := h
  induction U using Polynomial.induction_on with
  | C c => rw [C_comp, right_C]
  | add F G hF hG => rw [add_comp, map_add, hF, hG, map_add]
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc, mul_comp, map_mul, ih, X_comp, right_P, map_mul]

theorem fixed_input (P : T[X]) (a b : T) : InParameter P (C a * P + C b) :=
  ⟨C a * X + C b, by rw [add_comp, mul_comp, C_comp, X_comp, C_comp]⟩

theorem right_of_equal {x : T[X]} (hx : InParameter P x)
    (hρ : ∀ G, ρ G = 0 ↔ x ∣ G) (he : ρ G = ρ H) : right ρ P G = right ρ P H := by
  have h : right ρ P x = 0 := by
    rw [fixed_parameter ρ hx, left_apply, (hρ x).mpr (dvd_refl _), map_zero]
  have hd : x ∣ G-H := (hρ _).mp (by rw [map_sub, he, sub_self])
  rw [← sub_eq_zero, ← map_sub]
  exact zero_dvd_iff.mp (h ▸ _root_.map_dvd (right ρ P) hd)

theorem norm_of_equal [Nontrivial T] [Nontrivial R]
    (hm : P.Monic) (hp : 0 < P.natDegree) {x : T[X]} (hx : InParameter P x)
    (hρ : ∀ G, ρ G = 0 ↔ x ∣ G) (he : ρ G = ρ H) :
    ρ (normP P G) = ρ (normP P H) := by
  rw [map_normP hm hp, map_normP hm hp]
  have h := right_of_equal (P := P) (ρ := ρ) (G := G) (H := H) hx hρ he
  rw [right_apply, right_apply] at h
  exact res_eq_mk (relation_monic hm hp (ρ.comp C) (ρ P)) h

end KorasRussell.Cylinders.Separated
