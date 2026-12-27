module

public import KorasRussell.Cylinders.Bases.DerivationTransfer

/-!
# Triangular derivations on a hypersurface presentation

These derivations work for any presentation with the given single
relation, including the presentation transported by an isomorphism.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.LND

namespace KorasRussell.Bases

variable (k : Type*) [CommRing k] (p q d r s : ℕ)

private def direction : Fin 4 → Ambient k :=
  ![0, (-(r : Ambient k)) * (p : Ambient k) * X 2^(p-1) + (-(s : Ambient k)) * (q : Ambient k) * X 3^(q-1),
    (r : Ambient k) * X 0^d, (s : Ambient k) * X 0^d]

private theorem direction_eq :
    mkDerivation k (direction k p q d r s) (equation k p q d) = 0 := by
  simp only [equation, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    mkDerivation_X, smul_eq_mul, nsmul_eq_mul]
  simp [direction]
  ring

private theorem direction_nilpotent :
    LocallyNilpotent (mkDerivation k (direction k p q d r s)) := by
  let D := mkDerivation k (direction k p q d r s)
  have hc (n : ℕ) : Killed D (n : Ambient k) :=
    Killed.of_derivative_zero (D.map_natCast n)
  have hc' (n : ℕ) : Killed D (-(n : Ambient k)) :=
    Killed.of_derivative_zero (by rw [map_neg, D.map_natCast, neg_zero])
  have hx : Killed D (X 0) := Killed.of_derivative_zero (by simp [D, direction])
  have hz : Killed D (X 2) := by
    apply Killed.of_apply
    rw [show D (X 2) = (r : Ambient k) * X 0 ^ d by simp [D, direction]]
    exact (hc r).mul (hx.pow d)
  have ht : Killed D (X 3) := by
    apply Killed.of_apply
    rw [show D (X 3) = (s : Ambient k) * X 0 ^ d by simp [D, direction]]
    exact (hc s).mul (hx.pow d)
  apply nilpotent_of_generators (π := AlgHom.id k (Ambient k)) (fun a => ⟨a, rfl⟩)
  intro i
  change Killed D (X i)
  fin_cases i
  · exact hx
  · apply Killed.of_apply
    change Killed D (D (X 1))
    rw [show D (X 1) = (-(r : Ambient k)) * (p : Ambient k) * X 2 ^ (p-1) +
        (-(s : Ambient k)) * (q : Ambient k) * X 3 ^ (q-1) by simp [D, direction]]
    exact (((hc' r).mul (hc p)).mul (hz.pow _)).add (((hc' s).mul (hc q)).mul (ht.pow _))
  · exact hz
  · exact ht

variable {k p q d}
variable {A : Type*} [CommRing A] [Algebra k A] {π : Ambient k →ₐ[k] A}

theorem triangular (hπ : Function.Surjective π)
    (hk : ∀ f, π f = 0 ↔ equation k p q d ∣ f) :
    ∃ D : Derivation k A A, LocallyNilpotent D ∧ D (π (X 0)) = 0 ∧
      D (π (X 2)) = r * π (X 0 ^ d) ∧ D (π (X 3)) = s * π (X 0 ^ d) := by
  let δ := mkDerivation k (direction k p q d r s)
  have h : π (δ (equation k p q d)) = 0 := by
    dsimp only [δ]
    rw [direction_eq, map_zero]
  obtain ⟨D, hD⟩ := descend hπ hk h
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨f, rfl⟩ := hπ a
    obtain ⟨n, hn⟩ := direction_nilpotent k p q d r s f
    refine ⟨n, ?_⟩
    rw [← hD.iterate_right n _, show δ^[n] f = 0 from hn, map_zero]
  · rw [← hD _]
    simp [δ, direction]
  · rw [← hD _]
    simp [δ, direction]
  · rw [← hD _]
    simp [δ, direction]

theorem axis_invariant [IsDomain k] (hπ : Function.Surjective π)
    (hk : ∀ f, π f = 0 ↔ equation k p q d ∣ f) {a : A}
    (ha : a ∈ ({π (X 0), π (X 2), π (X 3)} : Set A)) :
    ∃ D : Derivation k A A, D ≠ 0 ∧ LocallyNilpotent D ∧ D a = 0 := by
  have hx : π (X 0 ^ d) ≠ 0 := by
    intro h
    apply pow_ne_zero d (X_ne_zero (R := k) (0 : Fin 4))
    exact zero_of_dvd_of_degree_lt (i := 1) ((hk _).mp h) (by
      rw [degreeOf_X_pow_of_ne _ (by decide : (1 : Fin 4) ≠ 0), original_degree_y]
      decide)
  obtain ⟨Z, hZ, hz₀, hz₂, hz₃⟩ := triangular 1 0 hπ hk
  obtain ⟨T, hT, ht₀, ht₂, ht₃⟩ := triangular 0 1 hπ hk
  have hZn : Z ≠ 0 := by
    intro h
    apply hx
    simpa [h] using hz₂.symm
  have hTn : T ≠ 0 := by
    intro h
    apply hx
    simpa [h] using ht₃.symm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl
  · exact ⟨Z, hZn, hZ, hz₀⟩
  · exact ⟨T, hTn, hT, by simpa using ht₂⟩
  · exact ⟨Z, hZn, hZ, by simpa using hz₃⟩

end KorasRussell.Bases
