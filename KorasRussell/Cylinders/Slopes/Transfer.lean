module

public import KorasRussell.Cylinders.Bases.DerivationTransfer
public import Mathlib.Tactic.Choose

/-!
# Taking the leading part of a derivation on a hypersurface

A controlled choice of representatives ensures that at least one
generator retains a nonzero leading image. This version allows an
arbitrary finite set of generators and two different quotient maps.
-/

public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases
open KorasRussell.LND

namespace KorasRussell.Cylinders.Slopes

variable {k A R σ : Type*} [Field k] [Fintype σ] [CommRing A] [Algebra k A]
variable [CommRing R] [Algebra k R]
variable {π : MvPolynomial σ k →ₐ[k] A} {ρ : MvPolynomial σ k →ₐ[k] R}
variable {F G : MvPolynomial σ k} {w : σ → Weight} {l : Weight}

theorem transfer (hπ : Function.Surjective π) (hρ : Function.Surjective ρ)
    (hk : ∀ f, π f = 0 ↔ F ∣ f) (hg : ∀ g, ρ g = 0 ↔ G ∣ g)
    (he : Leading w l F G) (hne : G ≠ 0)
    (hr : ∀ a, ∃ f, π f = a ∧ ∀ r g, Leading w r f g → g ≠ 0 → ρ g ≠ 0)
    {D : Derivation k A A} (hn : LocallyNilpotent D) (hd : D ≠ 0) :
    ∃ (E : Derivation k R R) (s : Weight), LocallyNilpotent E ∧
      (∃ i : σ, E (ρ (X i)) ≠ 0) ∧
      (∀ i n, ∃ g, IsWeightedHomogeneous w g (w i + n • s) ∧ ρ g = E^[n] (ρ (X i))) ∧
      ∀ {r : Weight} {f g : MvPolynomial σ k}, Leading w r f g →
        D (π f) = 0 → E (ρ g) = 0 := by
  have rel {f g : MvPolynomial σ k} {r : Weight} (h : Leading w r f g) (hf : π f = 0) :
      ρ g = 0 := (hg _).mpr (he.dvd hne h ((hk _).mp hf))
  choose v hv hv' using fun i => hr (D (π (X i)))
  have hD := semiconj_of_generators hv
  have hvn : ∃ i, v i ≠ 0 := by
    obtain ⟨i,hi⟩ := nonzero_generator hπ (D := D) (by
      by_contra! h
      exact hd (Derivation.ext h))
    exact ⟨i,fun h => hi (by rw [← hv,h,map_zero])⟩
  obtain ⟨s,u,hu,i,hi⟩ := Leading.exists_shift w v hvn
  have h₀ : ρ (mkDerivation k u G) = 0 := by
    apply rel (he.derivative hu)
    rw [hD _,(hk _).mpr (dvd_refl _),map_zero]
  obtain ⟨E,hE⟩ := descend hρ hg h₀
  have hX (i : σ) (n : ℕ) := (Leading.self (isWeightedHomogeneous_X k w i)).iterate hu n
  refine ⟨E,s,nilpotent_of_generators hρ (fun j => ?_),⟨i,?_⟩,?_,?_⟩
  · obtain ⟨n,hn⟩ := hn (π (X j))
    refine ⟨n,?_⟩
    rw [← hE.iterate_right n _]
    apply rel (hX j n)
    rwa [hD.iterate_right n _]
  · rw [← hE _,mkDerivation_X]
    exact hv' i _ _ (hu i) hi
  · intro j n
    exact ⟨_,(hX j n).homogeneous,hE.iterate_right n _⟩
  · intro r f g hfg hf
    rw [← hE _]
    apply rel (hfg.derivative hu)
    rwa [hD _]

end KorasRussell.Cylinders.Slopes
