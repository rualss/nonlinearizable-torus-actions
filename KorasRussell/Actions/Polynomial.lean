module

public import KorasRussell.Actions.Basic

/-!
# Polynomial automorphisms of affine space

Natural changes of coordinates are exactly the maps given on complex
points by a polynomial tuple with polynomial inverse. Pointwise inverse
identities suffice because the ground field is infinite.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus MvPolynomial

variable {n m : ℕ}

namespace Change

abbrev Tuple (n : ℕ) := Fin n → MvPolynomial (Fin n) ℂ

def value (F : Tuple n) {R : Type} [CommRing R] [Algebra ℂ R] (p : Space n R) :=
  aeval p ∘ F

theorem map_value (F : Tuple n) {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R]
    [Algebra ℂ S] (f : R →ₐ[ℂ] S) (p : Space n R) : f ∘ value F p = value F (f ∘ p) := by
  change ⇑(f.comp (aeval p)) ∘ F = _
  rw [comp_aeval]
  rfl

theorem inverse (F G : Tuple n)
    (h : ∀ p : Space n ℂ, value G (value F p) = p)
    {R : Type} [CommRing R] [Algebra ℂ R] (p : Space n R) :
    value G (value F p) = p := by
  have H : value G F = (X : Tuple n) := by
    funext i
    apply MvPolynomial.funext
    intro w
    have hh := map_value G (aeval w) F
    change aeval w ∘ value G F = value G (value F w) at hh
    rw [h] at hh
    exact (congrFun hh i).trans (aeval_X w i).symm
  have H' := map_value G (aeval p) F
  rw [H] at H'
  exact H'.symm.trans (funext (aeval_X p))

def ofPolynomial (F G : Tuple n)
    (hl : ∀ p : Space n ℂ, value G (value F p) = p)
    (hr : ∀ p : Space n ℂ, value F (value G p) = p) : Change n where
  app := ⟨value F,value G,inverse F G hl,inverse G F hr⟩
  natural := map_value F

end Change

open Change

/-- The nonlinearity assertion uses every polynomial coordinate system,
with no condition at the origin. -/
theorem Action.linearizable_iff (A : Action n m) :
    A.Linearizable ↔
      ∃ F G : Fin n → MvPolynomial (Fin n) ℂ,
        (∀ p : Space n ℂ, aeval (aeval p ∘ F) ∘ G = p) ∧
        (∀ p : Space n ℂ, aeval (aeval p ∘ G) ∘ F = p) ∧
        ∀ g : GroupT m ℂ, ∃ L : Space n ℂ →ₗ[ℂ] Space n ℂ,
          ∀ p : Space n ℂ, aeval (A.act g p) ∘ F = L (aeval p ∘ F) := by
  constructor
  · rintro ⟨J,hJ⟩
    obtain ⟨F,G,h⟩ := J.polynomial
    refine ⟨F,G,fun p => ?_,fun p => ?_,fun g => ?_⟩
    · rw [← (h p).1,← (h _).2,Equiv.symm_apply_apply]
    · rw [← (h p).2,← (h _).1,Equiv.apply_symm_apply]
    · obtain ⟨L,hL⟩ := hJ g
      exact ⟨L,fun p => by rw [← (h _).1,← (h p).1,hL]⟩
  · rintro ⟨F,G,hl,hr,h⟩
    exact ⟨ofPolynomial F G hl hr,h⟩

end KorasRussell.Actions
