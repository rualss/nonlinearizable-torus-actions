module

public import KorasRussell.Cylinders.Linear.ScalarSpecialization

/-!
# Comparing two pullbacks with the same parameter

Scalar residues force the difference of the two pullbacks to vanish
at all scalar points off finitely many fibres and one coefficient divisor.
On a finite type algebra this gives nilpotence after multiplying by
a single nonzero function. Regularity removes the multiplier.
-/

public section
noncomputable section

namespace KorasRussell.Cylinders.Linear

universe u

variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {b g : S}
variable {Z : Type*} [CommRing Z] [Algebra k Z]

private theorem at_scalar {α β : k} (φ : S →ₐ[k] k) (h : φ b = α)
    (hd : b - algebraMap k S α ∣ g - algebraMap k S β) : φ g = β := by
  have he := map_dvd φ hd
  rwa [map_sub, map_sub, h, φ.commutes, φ.commutes, Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply, sub_self, zero_dvd_iff, sub_eq_zero] at he

theorem nil_difference [IsDomain S] [IsAlgClosed k] [Algebra.FiniteType k Z]
    (hb : Transcendental k b) (hg : IsAlgebraic (Algebra.adjoin k {b}) g)
    (hs : ∀ α : k, b ≠ algebraMap k S α)
    (hp : ∃ U : Set k, U.Finite ∧ ∀ α : k, α ∉ U → Prime (b - algebraMap k S α))
    (η ξ : S →ₐ[k] Z) (he : η b = ξ b) (hr : ∀ a : S, a ≠ 0 → IsLeftRegular (η a)) :
    IsNilpotent (η g - ξ g) := by
  classical
  obtain ⟨U, hU, hpr⟩ := hp
  obtain ⟨r, hr₀, hres⟩ := scalar_residues hb hg
  let L := r * ∏ α ∈ hU.toFinset, (b - algebraMap k S α)
  have hL : L ≠ 0 := mul_ne_zero hr₀
    (Finset.prod_ne_zero_iff.mpr (fun α _ => sub_ne_zero.mpr (hs α)))
  have hnil : IsNilpotent (η L * (η g - ξ g)) := by
    apply nilpotent_of_points (k := k)
    intro ψ
    rw [map_mul, map_sub]
    by_cases hψ : ψ (η L) = 0
    · rw [hψ, zero_mul]
    let φ := ψ.comp η
    let α := φ b
    have hu : φ L ≠ 0 := hψ
    dsimp only [L] at hu
    rw [map_mul, map_prod] at hu
    have hα : φ (b - algebraMap k S α) = 0 := by
      rw [map_sub, φ.commutes, Algebra.algebraMap_self_apply]
      exact sub_self _
    have hgood : α ∉ U := by
      intro hα'
      exact right_ne_zero_of_mul hu (Finset.prod_eq_zero (hU.mem_toFinset.mpr hα') hα)
    have hnd : ¬ (b - algebraMap k S α) ∣ r := by
      intro hdiv
      have hh := map_dvd φ hdiv
      rw [hα, zero_dvd_iff] at hh
      exact left_ne_zero_of_mul hu hh
    obtain ⟨β, hβ⟩ := hres α (hpr α hgood) hnd
    have hη : ψ (η g) = β := at_scalar φ rfl hβ
    have hξ : ψ (ξ g) = β := at_scalar (ψ.comp ξ) (congrArg ψ he.symm) hβ
    rw [hη, hξ, sub_self, mul_zero]
  obtain ⟨n, hn⟩ := hnil
  rw [mul_pow] at hn
  exact ⟨n, ((hr L hL).pow n) (hn.trans (mul_zero _).symm)⟩

end KorasRussell.Cylinders.Linear
