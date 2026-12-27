module

public import KorasRussell.Approximation.Residue
public import KorasRussell.Approximation.Hensel
public import KorasRussell.Quadrics.Conjugation

/-!
# Outer operations on the quadratic chart

When the matrix and the second scalar span the residue algebra, the first
scalar may hold the coefficient of an elementary operation. The elementary
factorization below keeps this generation property at every step.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Approx

open Quadric

variable {k O A D : Type*} [CommRing k] [CommRing O] [CommRing A] [CommRing D]
  [Algebra k O] [Algebra k A] [Algebra k D] [TopologicalSpace D] [IsTopologicalRing D]

def Ready (E : Evaluation k A D) (t : O) (g : O →ₐ[k] D) (δ : A) (p : Frame O) : Prop :=
  Spans k t p ∧ ∀ u : D, E.Reach δ {p.map g.toRingHom with u := u}

variable {E : Evaluation k A D} {t : O} {g : O →ₐ[k] D} {M : Parameter k D}
  {δ : A} {p q : Frame O}

theorem Realization.ready (H : Realization E t g M) (hp : Spans k t p) {u : D}
    (h : E.Reach δ {p.map g.toRingHom with u := u}) : Ready E t g δ p := by
  refine ⟨hp, fun z => ?_⟩
  exact h.replaceU z fun U hU => H.full hp U hU

theorem Ready.lower (h : Ready E t g δ p) (H : Realization E t g M)
    {c : O} (hc : Constant k t c) : Ready E t g δ (p.lower c) := by
  have he := (h.2 (g c)).lower (g c) (fun _ _ _ hu _ => hu)
  apply H.ready (h.1.lower hc) (u := g c)
  convert he using 2
  ext <;> simp [Frame.map, Frame.lower, map_ofNat]

theorem Ready.upper (h : Ready E t g δ p) (H : Realization E t g M)
    {c : O} (hc : Constant k t c) : Ready E t g δ (p.upper c) := by
  have he := (h.2 (g c)).upper (g c) (fun _ _ _ hu _ => hu)
  apply H.ready (h.1.upper hc) (u := g c)
  convert he using 2
  ext <;> simp [Frame.map, Frame.upper, map_ofNat]

theorem Ready.act (h : Ready E t g δ p) (H : Realization E t g M)
    [HenselianRing O (Ideal.span {t})] {a b c d : O} (hd : a*d-b*c = 1)
    (ha : t ∣ a-1) (hb : t ∣ b) (hc : t ∣ c) :
    Ready E t g δ (p.act a b c d) := by
  obtain ⟨i, hi, hi'⟩ := unit_lift ha
  have h₁ := h.upper H (Constant.zero k (hb.mul_right i))
  have h₂ := h₁.lower H (Constant.one k ha).neg
  have h₃ := h₂.upper H (Constant.zero k hi')
  have h₄ := h₃.lower H (c := 1) (fun U _ => U.one_mem)
  have h₅ := h₄.upper H (Constant.zero k ha)
  rw [← Frame.decompose hi hd]
  exact h₅.lower H (Constant.zero k (hc.mul_right i))

omit [IsTopologicalRing D] in
theorem Ready.change_scalars (h : Ready E t g δ p) (u : O) :
    Ready E t g δ {p with u := u} :=
  ⟨fun U ht => h.1 U ht, h.2⟩

theorem Ready.move (h : Ready E t g δ p) (H : Realization E t g M)
    [HenselianRing O (Ideal.span {t})] (h₂ : IsUnit (2 : O))
    {b : O} (hp : p.Quad b) (hq : q.Quad b) (Y : O)
    (h₁ : t ∣ p.v - q.x*Y - 1) (h₂' : t ∣ q.v - p.x*Y - 1)
    (h₃ : t ∣ q.d - p.d) (hw : p.w = q.w) :
    Ready E t g δ q := by
  let a := p.v - q.x*Y
  let c := Y*(q.d-p.d)
  let d := q.v - p.x*Y
  let z := q.d-p.d
  have hdet : t ∣ a*d-z*c-1 := by
    have H₁ : t ∣ (a-1)*d + (d-1) - z*c :=
      dvd_sub (dvd_add (h₁.mul_right d) h₂') (h₃.mul_right c)
    convert H₁ using 1
    ring
  obtain ⟨r, hr, hr'⟩ := inverse_sqrt h₂ hdet
  have hd : (r*a)*(r*d) - (r*z)*(r*c) = 1 := by linear_combination hr
  have ha : t ∣ r*a-1 := by
    have H₁ : t ∣ r*(a-1)+(r-1) := dvd_add (h₁.mul_left r) hr'
    convert H₁ using 1
    ring
  have ho := h.act H hd ha (h₃.mul_left r) ((h₃.mul_left Y).mul_left r)
  have he : p.act (r*a) (r*z) (r*c) (r*d) = {q with u := p.u, w := p.w} :=
    Frame.move_between hp hq Y r hd
  rw [he, hw] at ho
  exact ho.change_scalars q.u

end KorasRussell.Approx
