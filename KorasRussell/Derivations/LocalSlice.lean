module

public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Away.Basic
public import KorasRussell.Derivations.Slice

/-!
# Local slices and a localization criterion

The denominator required to express an element in the polynomial chart can
be bounded by its nilpotence index. We clear denominators before localizing.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

/-- An injective map whose image contains some multiple of each element by
a power of the chosen denominator induces an isomorphism of localizations. -/
theorem localizationEquiv {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] (g : R →ₐ[k] S) (f : R)
    (A T : Type*) [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]
    [Algebra R A] [Algebra S T] [IsScalarTower k R A] [IsScalarTower k S T]
    [IsLocalization.Away f A] [IsLocalization.Away (g f) T]
    (hi : Function.Injective g) (hs : ∀ s : S, ∃ (n : ℕ) (x : R), g x = g f ^ n * s) :
    ∃ e : A ≃ₐ[k] T, ∀ x : R, e (algebraMap R A x) = algebraMap S T (g x) := by
  let h := (IsScalarTower.toAlgHom k S T).comp g
  let : Algebra R T := h.toRingHom.toAlgebra
  have hh (x : R) : algebraMap R T x = algebraMap S T (g x) := rfl
  have : IsScalarTower k R T := IsScalarTower.of_algebraMap_eq fun r => (h.commutes r).symm
  have : IsLocalization.Away f T := by
    refine IsLocalization.Away.mk f ?_ (fun t => ?_) (fun x y hxy => ?_)
    · rw [hh]
      exact IsLocalization.Away.algebraMap_isUnit _
    · obtain ⟨n, s, ht⟩ := IsLocalization.Away.surj (g f) t
      obtain ⟨m, x, hx⟩ := hs s
      refine ⟨n+m, x, ?_⟩
      rw [hh, hh, hx, map_mul, map_pow, pow_add, ← mul_assoc, ht, mul_comm]
    · rw [hh, hh] at hxy
      obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (g f) hxy
      refine ⟨n, hi ?_⟩
      rw [map_mul, map_mul, map_pow, hn]
  let e := IsLocalization.algEquiv (.powers f) A T
  exact ⟨e.restrictScalars k, fun x => e.commutes x⟩

variable {k B : Type*} [Field k] [CharZero k] [CommRing B] [Algebra k B]
variable {D : Derivation k B B} {s : B}

/-- A quantitative version of the local slice lemma before localization. -/
theorem clearSlice (hc : D (D s) = 0) {x : B} {n : ℕ} (hx : D^[n] x = 0) :
    ∃ p : Polynomial (constants D), aeval s p = D s ^ n * x := by
  induction n generalizing x with
  | zero =>
    exact ⟨0, by rw [map_zero, pow_zero, one_mul]; exact hx.symm⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (x := D x) (by rwa [Function.iterate_succ_apply] at hx)
    obtain ⟨q, rfl⟩ := derivative_surjective k ↥(constants D) p
    have hc' : D s ^ (n + 1) * x - aeval s q ∈ constants D := by
      rw [mem_constants, map_sub, on_poly, hp, D.leibniz, D.leibniz_pow,
        hc, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul, pow_succ,
        mul_right_comm, sub_self]
    refine ⟨C ⟨_, hc'⟩ + q, ?_⟩
    rw [map_add, aeval_C]
    exact sub_add_cancel _ _

attribute [local instance] Polynomial.algebra in
/-- Inverting the invariant derivative makes the local slice a free coordinate. -/
theorem localSlice (D : Derivation k B B) (s : B) (hn : LocallyNilpotent D)
    (hs : IsLeftRegular (D s)) (hc : D (D s) = 0) :
    let f : constants D := ⟨D s, hc⟩
    ∃ e : Polynomial (Localization.Away f) ≃ₐ[k] Localization.Away (D s),
      e X = algebraMap B _ s ∧
      ∀ a : constants D, e (C (algebraMap (constants D) (Localization.Away f) a)) =
        algebraMap B _ (a : B) := by
  intro f
  let g := (aeval (R := ↥(constants D)) s).restrictScalars k
  have gC (a : constants D) : g (C a) = (a : B) := aeval_C s a
  have gX : g X = s := aeval_X s
  have gf : g (C f) = D s := gC f
  have ha : IsLocalization.Away (C f) (Polynomial (Localization.Away f)) := by
    unfold IsLocalization.Away
    rw [← Submonoid.map_powers]
    exact Polynomial.isLocalization _ _
  have hb : IsLocalization.Away (g (C f)) (Localization.Away (D s)) := by
    rw [gf]
    infer_instance
  have surj (x : B) : ∃ (n : ℕ) (p : Polynomial (constants D)), g p = g (C f) ^ n * x := by
    obtain ⟨n, hx⟩ := hn x
    rw [gf]
    exact ⟨n, clearSlice hc hx⟩
  obtain ⟨e, he⟩ := localizationEquiv g (C f) (Polynomial (Localization.Away f))
    (Localization.Away (D s)) (localSlice_injective hs) surj
  refine ⟨e, ?_, fun a => ?_⟩
  · simpa only [Polynomial.algebraMap_def, coe_mapRingHom, map_X, gX] using he X
  · simpa only [Polynomial.algebraMap_def, coe_mapRingHom, map_C, gC] using he (C a)

end KorasRussell.LND
