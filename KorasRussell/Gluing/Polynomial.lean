module

public import KorasRussell.Gluing.Dilate
public import KorasRussell.CyclicCovers.Maps
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Gluing a polynomial presentation along a principal divisor

The base is a polynomial algebra over a field. We are given coordinates
on the complement of the divisor whose base part is integral and induces
an isomorphism on the divisor, independently of the free variables.
The proof constructs the other coordinates, and hence a global equivalence,
by a single further dilation. It uses only finite-order representatives.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing

open MvPolynomial

variable {A R : Type*} [CommRing A] [CommRing R] {n : ℕ}

theorem scale_congr (x : R) (b : Poly n R) (h : C x ∣ b - C (eval 0 b)) (l : ℕ) :
    C x ∣ b - scale (x^l) b := by
  have hh := map_dvd (scale (n := n) (x^l)) h
  rw [scale_C, map_sub, scale_C] at hh
  exact dvd_sub_trans h (dvd_sub_comm.mp hh)

theorem scale_closed {x : A} {t : R} {f : A →+* Poly n R}
    (hf : f x = C t) (h : ∀ a, C t ∣ f a - C (eval 0 (f a)))
    (hc : Closed (C x) (eval₂Hom f (X : Fin n → Poly n R))) (l : ℕ) :
    Closed (C x) (eval₂Hom ((scale (n := n) (t^l)).toRingHom.comp f) X) := by
  apply hc.congr
  · rw [eval₂Hom_C, eval₂Hom_C, RingHom.comp_apply, hf]
    exact scale_C _ _
  · intro p
    rw [eval₂Hom_C, hf]
    exact congr_eval₂ (fun a => scale_congr t (f a) (h a) l) (by simp) p

variable {k : Type*} [Field k] {s : ℕ} {x : Poly s k} {t : R}

/-- Constructing the free coordinates in a ring-theoretic form.
Here `u` may be any list of integral generators off the divisor. -/
theorem glue_coordinates (hx : x ≠ 0) (hn : ¬IsUnit x)
    (ht : IsLeftRegular (C t : Poly n R))
    (f : Poly s k →+* Poly n R) (hf : f x = C t)
    (h : ∀ a, C t ∣ f a - C (eval 0 (f a)))
    (hc : Closed (C x) (eval₂Hom f (X : Fin n → Poly n R)))
    (u : Fin n → Poly n R) (ho : Covers (C t) (eval₂Hom f u)) :
    ∃ (l : ℕ) (γ : Fin n → Poly n R), Function.Bijective
      (eval₂Hom ((scale (n := n) (t^l)).toRingHom.comp f) γ) := by
  obtain ⟨m, hm⟩ := inverse_powers hf ho
  let l := m+1
  obtain ⟨P, hp⟩ := approximate hf hc u (m+l+1)
  have hi := inverse_approximation hf ht hc hp hm
  obtain ⟨U, D, he, hd⟩ := inverse_jet x m l P hi
  obtain ⟨V, W, hW, hv, hw⟩ := polynomial_lattice hx hn m (jac P) U D he hd
  obtain ⟨γ, hγ, ho'⟩ := normalized_maps hf m l (Nat.lt_succ_self m) P hp ho V W hW hv hw
    (scale_closed hf h hc l)
  have he' : eval₂Hom ((scale (t^l)).toRingHom.comp f) γ (C x) = C t := by
    rw [eval₂Hom_C, RingHom.comp_apply, hf]
    exact scale_C _ _
  refine ⟨l, γ, hγ.global ?_ (by rwa [he']) (by rwa [he'])⟩
  intro hu
  have hu' := hu.map (eval 0)
  rw [eval_C] at hu'
  exact hn hu'

variable [Algebra k R]

/-- Global equivalence obtained from a presentation on the punctured
base and a closed-fibre isomorphism. The new base coordinates have
the same reductions as the prescribed ones. -/
theorem glue_polynomial (hx : x ≠ 0) (hn : ¬IsUnit x)
    (ht : IsLeftRegular (C t : Poly n R))
    (f : Poly s k →ₐ[k] Poly n R) (hf : f x = C t)
    (h : ∀ a, C t ∣ f a - C (eval 0 (f a)))
    (hc : Closed (C x) (eval₂Hom f.toRingHom (X : Fin n → Poly n R)))
    (u : Fin n → Poly n R) (ho : Covers (C t) (eval₂Hom f.toRingHom u)) :
    ∃ e : Poly n (Poly s k) ≃ₐ[k] Poly n R, e (C x) = C t ∧
        ∀ a, C t ∣ e (C a) - f a := by
  obtain ⟨l, γ, hb⟩ := glue_coordinates hx hn ht f.toRingHom hf h hc u ho
  let g := ((scale (n := n) (t^l)).restrictScalars k).comp f
  let F := PolynomialCover.extend g γ
  have hF (a : Poly s k) : F (C a) = scale (t^l) (f a) := PolynomialCover.extend_C _ _ _
  refine ⟨AlgEquiv.ofBijective F hb, ?_, ?_⟩
  · change F (C x) = C t
    rw [hF, hf, scale_C]
  · intro a
    change C t ∣ F (C a) - f a
    rw [hF, dvd_sub_comm]
    exact scale_congr _ _ (h a) l

end KorasRussell.Gluing
