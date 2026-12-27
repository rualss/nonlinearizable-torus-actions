module

public import KorasRussell.Gluing.Coordinates

/-!
# Dilation and translation on the free coordinates

For each lattice column we divide its translated image by a power of
the parameter. The resulting polynomial and its precise reduction are
constructed simultaneously, so no regularity of a rational expression
is assumed.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing
open MvPolynomial Matrix

variable {A R : Type*} [CommRing A] [CommRing R] {n : ℕ}

theorem weight_map {B : Type*} [CommRing B]
    (f : A →+* R) (g : R →+* B) (v : Fin n → A) (u : Fin n → R) :
    g (weight f v u) = weight (g.comp f) v (g ∘ u) := by
  simp [weight]

theorem weight_combination (f : A →+* R) (v : Fin n → A) (u : Fin n → R)
    (P : Fin n → Poly n A) :
    weight f v (fun i => eval₂Hom f u (P i)) = eval₂Hom f u (combination v P) := by
  simp [weight, combination]

/-- Divide the first-order formula, keeping the order-one error. -/
theorem take_coordinate {a b t : R} {m : ℕ} (h : t^(m+1) ∣ a - t^m*b) :
    ∃ γ, t^m*γ = a ∧ t ∣ γ-b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨b + t*c, ?_, c, by ring⟩
  rw [pow_succ] at hc
  linear_combination -hc

variable {x : A} {t : R} {f : A →+* Poly n R} {u : Fin n → Poly n R}

/-- Normalize one column. The numerator is an actual polynomial in
the original coordinate ring, and its reduction is a linear form. -/
theorem normalize_column (hf : f x = C t) (m l : ℕ) (hl : m < l)
    (P : Fin n → Poly n A)
    (hp : ∀ i, C (t^(m+l+1)) ∣ u i - eval₂Hom f X (P i))
    (v w : Fin n → A) (hw : jac P *ᵥ v = x^m • w) :
    let σ := (scale (n := n) (t^l)).toRingHom
    let g := σ.comp f
    ∃ γ : Poly n R,
      g x ^ (m+l) * γ = weight g v (σ ∘ u) - g (eval 0 (combination v P)) ∧
      g x ∣ γ - weight g w X := by
  intro σ g
  have hC (a : R) : σ (C a) = C a := scale_C _ _
  have hg : g x = C t := by rw [show g = σ.comp f from rfl, RingHom.comp_apply, hf, hC]
  let F := combination v P
  have ha := weight_congr (f := f) hp v
  rw [weight_combination f v X P] at ha
  have hb := map_dvd σ ha
  rw [hC, map_sub, weight_map, scale_eval hf l] at hb
  have ht := map_dvd (eval₂Hom g (X : Fin n → Poly n R)) (first_order x m l hl P v w hw)
  rw [eval₂Hom_C, map_pow g, map_sub, map_sub, eval₂Hom_C, map_mul, eval₂Hom_C,
    map_pow g, form_eval] at ht
  apply take_coordinate
  have hb' : g x ^ (m+l+1) ∣ weight g v (σ ∘ u) - eval₂Hom g X (scale (x^l) F) := by
    rw [hg, ← map_pow]
    exact hb
  convert dvd_add hb' ht using 1
  dsimp only [F]
  ring

theorem normalized_maps [IsNoetherianRing A]
    (hf : f x = C t) (m l : ℕ) (hl : m < l)
    (P : Fin n → Poly n A)
    (hp : ∀ i, C (t^(m+l+1)) ∣ u i - eval₂Hom f X (P i))
    (ho : Covers (C t) (eval₂Hom f u))
    (V W : Mat n A) (he : jac P * V = x^m • W)
    (hv : ∀ y, ∃ z, V *ᵥ z = x^m • y)
    (hw : ∀ y, ∃ z, ComplexityTwo.Projective.reduce x n (W *ᵥ z) =
      ComplexityTwo.Projective.reduce x n y)
    (hc : Closed (C x) (eval₂Hom ((scale (n := n) (t^l)).toRingHom.comp f) X)) :
    let g := (scale (n := n) (t^l)).toRingHom.comp f
    ∃ γ : Fin n → Poly n R, Closed (C x) (eval₂Hom g γ) ∧ Covers (C t) (eval₂Hom g γ) := by
  intro g
  have hcol (i : Fin n) : jac P *ᵥ V.col i = x^m • W.col i := by
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, he, Matrix.smul_mulVec,
      Matrix.mulVec_single_one]
  choose γ hg hγ using fun i => normalize_column hf m l hl P hp (V.col i) (W.col i) (hcol i)
  have he' : g x = C t := by
    change scale (t^l) (f x) = _
    rw [hf, scale_C]
  have ho' := covers_scaled ho l
  refine ⟨γ, closed_normalized x g hc W hw γ hγ, ?_⟩
  rw [← he']
  apply open_normalized x g ((scale (n := n) (t^l)).toRingHom ∘ u) _ V m hv γ
    (m+l) (fun i => eval 0 (combination (V.col i) P)) hg
  rw [he']
  exact ho'

end KorasRussell.Gluing
