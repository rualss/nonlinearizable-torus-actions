module

public import KorasRussell.Stabilization.Puncture

/-!
# From a chart on the zero section to an integral open step

There is no integrality requirement on either scalar of the open frame.
First we clear their values by rescaling both. Dilating the variables of
the source then clears every nonconstant term of all five entries.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open MvPolynomial Gluing Quadric

variable {k : Type*} [Field k] {n j : ℕ}

def AtZero (p : OpenRing k n) (a : Base k n) : Prop :=
  ∃ r : Base k n, eval 0 p = ι k n (a + KR.t k 2 n 2*r)

/-- The three conditions on the section. -/
def SectionValues (P : Frame (OpenRing k n)) : Prop :=
  AtZero P.x (KR.x k 2 n 2) ∧ AtZero P.v (KR.y k 2 n 2) ∧ AtZero P.d (KR.z k 2 n 2)

def dilate (k : Type*) [Field k] (n l : ℕ) : OpenRing k n →ₐ[k] OpenRing k n :=
  (scale (param k n ^ l)).restrictScalars k

@[simp] theorem dilate_C (l : ℕ) (a : Puncture k n) : dilate k n l (C a) = C a :=
  scale_C _ _

@[simp] theorem dilate_X (l : ℕ) (i : Fin 2) :
    dilate k n l (X i) = C (param k n ^ l) * X i := scale_X _ _

theorem dilate_surjective (k : Type*) [Field k] (n l : ℕ) :
    Function.Surjective (dilate k n l) := by
  let f : OpenRing k n →ₐ[k] OpenRing k n := (scale (invParam k n ^ l)).restrictScalars k
  have he : (dilate k n l).comp f = AlgHom.id k _ := by
    apply MvPolynomial.algHom_ext'
    · apply AlgHom.ext
      intro c
      change dilate k n l (scale (invParam k n ^ l) (C c)) = C c
      rw [scale_C, dilate_C]
    · intro i
      change dilate k n l (scale (invParam k n ^ l) (X i)) = X i
      rw [scale_X, map_mul, dilate_C, dilate_X, ← mul_assoc, ← map_mul, ← mul_pow,
        mul_comm (invParam k n), param_unit, one_pow, map_one, one_mul]
  exact fun a => ⟨f a, DFunLike.congr_fun he a⟩

theorem dilate_integral {p : OpenRing k n} {a : Base k n} (hp : AtZero p a) :
    ∃ l : ℕ, ∀ m ≥ l, ∃ b : Double k n,
      inc k n b = dilate k n m p ∧ t k n ∣ b - C a := by
  obtain ⟨r, hr⟩ := hp
  obtain ⟨l, hl⟩ := ComplexityTwo.Dilation.first (KR.t k 2 n 2) p
  refine ⟨l, fun m hm => ?_⟩
  obtain ⟨q, hq⟩ := hl m hm
  let s := KR.t k 2 n 2
  refine ⟨C (a+s*r) + t k n * q, ?_, ?_⟩
  · rw [map_add, inc_C, map_mul, inc_t]
    rw [hr] at hq
    exact hq.symm
  · exact ⟨C r + q, by unfold t s; rw [map_add, map_mul]; ring⟩

theorem clear_free_values (p q : OpenRing k n) :
    ∃ l : ℕ, AtZero (C (param k n)^l * p) 0 ∧ AtZero (C (param k n)^l * q) 0 := by
  obtain ⟨i, a, ha⟩ := clear_coefficient k n (eval 0 p)
  obtain ⟨j, b, hb⟩ := clear_coefficient k n (eval 0 q)
  refine ⟨i+j+1, ⟨KR.t k 2 n 2^j * a, ?_⟩, ⟨KR.t k 2 n 2^i * b, ?_⟩⟩
  · simp only [map_mul, map_pow, eval_C, zero_add, ha, pow_succ, pow_add, param]
    ring
  · simp only [map_mul, map_pow, eval_C, zero_add, hb, pow_succ, pow_add, param]
    ring

theorem integral_frame {p : Frame (OpenRing k n)}
    (he : p.Russell (C (param k n)^j))
    (hg : p.Generates k (C (param k n)) (C (invParam k n)))
    (hs : SectionValues p) :
    ∃ q : Frame (Double k n),
      (q.map (inc k n).toRingHom).Russell (C (param k n)^j) ∧
      (q.map (inc k n).toRingHom).Generates k (C (param k n)) (C (invParam k n)) ∧
      t k n ∣ q.x - xyz k n 0 ∧ t k n ∣ q.v - xyz k n 1 ∧ t k n ∣ q.d - xyz k n 2 := by
  obtain ⟨l, hU, hW⟩ := clear_free_values p.u p.w
  let r := ({p with u := C (param k n)^l * p.u, w := C (param k n)^l * p.w} :
    Frame (OpenRing k n))
  have hr : r.Russell (C (param k n)^j) := he
  have hgr : r.Generates k (C (param k n)) (C (invParam k n)) :=
    hg.scale_pair (param_unit_C k n) l
  obtain ⟨i₁,h₁⟩ := dilate_integral hs.1
  obtain ⟨i₂,h₂⟩ := dilate_integral hs.2.1
  obtain ⟨i₃,h₃⟩ := dilate_integral hs.2.2
  obtain ⟨i₄,h₄⟩ := dilate_integral hU
  obtain ⟨i₅,h₅⟩ := dilate_integral hW
  let m := i₁ + i₂ + i₃ + i₄ + i₅
  obtain ⟨a, ha, ha'⟩ := h₁ m (by omega)
  obtain ⟨b, hb, hb'⟩ := h₂ m (by omega)
  obtain ⟨c, hc, hc'⟩ := h₃ m (by omega)
  obtain ⟨d, hd, _⟩ := h₄ m (by omega)
  obtain ⟨e, he', _⟩ := h₅ m (by omega)
  let q : Frame (Double k n) := ⟨c,a,b,d,e⟩
  have eq : q.map (inc k n).toRingHom = r.map (dilate k n m).toRingHom := by
    exact Frame.ext hc ha hb hd he'
  refine ⟨q, ?_, ?_, ha', hb', hc'⟩
  · rw [eq]
    have h := hr.map (dilate k n m).toRingHom
    change (r.map _).Russell (dilate k n m (C (param k n)^j)) at h
    rwa [map_pow, dilate_C] at h
  · rw [eq]
    simpa only [dilate_C] using hgr.map_surjective (dilate k n m) (dilate_surjective k n m)

/-- A generating frame with the right section values supplies an
integral homomorphism, fixing the base parameter, which generates
after localization. Both independent variables are retained. -/
theorem open_of_frame (hn : 0 < n) {p : Frame (OpenRing k n)}
    (he : p.Russell (C (param k n)^j))
    (hg : p.Generates k (C (param k n)) (C (invParam k n)))
    (hs : SectionValues p) : OpenStep k j n := by
  obtain ⟨q, hq, hgen, hx, hy, hz⟩ := integral_frame he hg hs
  have hr : q.x + q.x^2*q.v + q.d^2 + t k n ^ j = 0 := by
    apply inc_injective k n hn
    rw [map_add, map_add, map_add, map_mul, map_pow, map_pow, map_pow, inc_t, map_zero]
    exact eq_neg_iff_add_eq_zero.mp hq
  let f := KR.lift k 2 j 2 q.x q.v q.d (t k n) hr
  let F : Double k j →ₐ[k] Double k n := PolynomialCover.extend f ![q.u, q.w]
  have hF : F (t k j) = t k n := by simp [F, f, t]
  have h₀ : F (xyz k j 0) = q.x := by simp [xyz, F, f]
  have h₁ : F (xyz k j 1) = q.v := by simp [xyz, F, f]
  have h₂ : F (xyz k j 2) = q.d := by simp [xyz, F, f]
  refine ⟨F, ⟨hF, fun i => ?_⟩, covers_of_generates hn F hF ?_⟩
  · fin_cases i
    · exact h₀.symm ▸ hx
    · exact h₁.symm ▸ hy
    · exact h₂.symm ▸ hz
  · rw [h₀, h₁, h₂, show F (X 0) = q.u by simp [F], show F (X 1) = q.w by simp [F]]
    exact hgen

end KorasRussell.Stable
