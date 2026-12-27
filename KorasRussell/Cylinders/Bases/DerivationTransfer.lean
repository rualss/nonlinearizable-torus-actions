module

public import KorasRussell.Cylinders.Bases.Cone
public import KorasRussell.Derivations.Flow

/-!
# Derivations on presented algebras

Local nilpotence can be checked on the generators. We use this both to
construct triangular derivations and to prove that taking leading parts
preserves local nilpotence on the initial hypersurface.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.LND

namespace KorasRussell.Bases

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- Eventual vanishing of the iterates at an individual element. -/
def Killed (D : Derivation k A A) (a : A) : Prop := ∃ n : ℕ, D^[n] a = 0

namespace Killed

variable {D : Derivation k A A} {a b : A}

theorem of_derivative_zero (h : D a = 0) : Killed D a := ⟨1, h⟩

theorem of_apply (h : Killed D (D a)) : Killed D a := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n+1, by rw [Function.iterate_succ_apply, hn]⟩

theorem add (ha : Killed D a) (hb : Killed D b) : Killed D (a+b) := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  refine ⟨n+m, ?_⟩
  rw [iterate_map_add, Function.iterate_add_apply _ _ _ b, hm, iterate_map_zero,
    Nat.add_comm, Function.iterate_add_apply, hn, iterate_map_zero, zero_add]

theorem mul (ha : Killed D a) (hb : Killed D b) : Killed D (a*b) := by
  obtain ⟨n, hn⟩ := ha
  induction n generalizing a b with
  | zero =>
    change a = 0 at hn
    exact ⟨0, show a*b = 0 by rw [hn, zero_mul]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hn
    obtain ⟨m, hm⟩ := hb
    induction m generalizing b with
    | zero =>
      change b = 0 at hm
      exact ⟨0, show a*b = 0 by rw [hm, mul_zero]⟩
    | succ m im =>
      apply of_apply
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
      exact (im (b := D b) (by rwa [Function.iterate_succ_apply] at hm)).add
        (ih ⟨m+1, hm⟩ hn)

theorem pow (ha : Killed D a) (n : ℕ) : Killed D (a^n) := by
  induction n with
  | zero => rw [pow_zero]; exact of_derivative_zero D.map_one_eq_zero
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end Killed

variable {σ : Type*} {π : MvPolynomial σ k →ₐ[k] A} {D : Derivation k A A}

theorem nilpotent_of_generators (hπ : Function.Surjective π)
    (h : ∀ i, Killed D (π (X i))) : LocallyNilpotent D := by
  intro a
  obtain ⟨f, rfl⟩ := hπ a
  change Killed D (π f)
  induction f using MvPolynomial.induction_on with
  | C c =>
    apply Killed.of_derivative_zero
    rw [show π (C c) = algebraMap k _ c from π.commutes c, D.map_algebraMap]
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | mul_X f i hf => rw [map_mul]; exact hf.mul (h i)

/-- Descent through a hypersurface presentation. -/
theorem descend (hπ : Function.Surjective π) {F : MvPolynomial σ k}
    (hk : ∀ f, π f = 0 ↔ F ∣ f) {δ : Derivation k (MvPolynomial σ k) (MvPolynomial σ k)}
    (hδ : π (δ F) = 0) :
    ∃ D : Derivation k A A, Function.Semiconj π δ D := by
  have h (f : MvPolynomial σ k) (hf : π f = 0) : π (δ f) = 0 := by
    obtain ⟨b, rfl⟩ := (hk _).mp hf
    rw [δ.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hδ,
      (hk F).mpr (dvd_refl _), zero_mul, mul_zero, add_zero]
  exact ⟨Derivation.liftOfSurjective hπ (d := δ) h,
    fun f => (Derivation.liftOfSurjective_apply hπ h f).symm⟩

/-- An ambient derivation agrees with a given one if it does on the generators. -/
theorem semiconj_of_generators {v : σ → MvPolynomial σ k}
    (h : ∀ i, π (v i) = D (π (X i))) : Function.Semiconj π (mkDerivation k v) D := by
  intro f
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [derivation_C, map_zero, show π (C c) = algebraMap k _ c from π.commutes c,
      D.map_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      mkDerivation_X, h, hf, map_mul, D.leibniz, smul_eq_mul, smul_eq_mul]

theorem nonzero_generator (hπ : Function.Surjective π) (hne : ∃ a, D a ≠ 0) :
    ∃ i : σ, D (π (X i)) ≠ 0 := by
  by_contra! h
  obtain ⟨a, ha⟩ := hne
  obtain ⟨f, rfl⟩ := hπ a
  apply ha
  clear ha
  induction f using MvPolynomial.induction_on with
  | C c => rw [show π (C c) = algebraMap k _ c from π.commutes c, D.map_algebraMap]
  | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
  | mul_X f i hf =>
    rw [map_mul, D.leibniz, hf, h, smul_zero, smul_zero, add_zero]

end KorasRussell.Bases
