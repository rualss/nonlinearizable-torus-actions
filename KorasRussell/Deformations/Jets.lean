module

public import KorasRussell.Deformations.Basic

/-!
# Prescribing two coordinates of a jet

The first-order motion of y is left free. This is what permits
realization of the other two components by genuine polynomial shears.
All compositions here are automorphisms of the four-variable ring.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

abbrev Auto (k : Type*) [CommRing k] := Ambient k ≃ₐ[k] Ambient k

def Jet (n : ℕ) (Z T : Ambient k) : Prop :=
  ∃ e : Auto k, e (X 0) = X 0 ∧ (∀ f, X 0^n ∣ e f - f) ∧
    (∃ u, e (X 2) = X 2 + X 0^n*(Z+X 0*u)) ∧
    (∃ v, e (X 3) = X 3 + X 0^n*(T+X 0*v))

theorem Jet.zero (n : ℕ) : Jet n (0 : Ambient k) 0 :=
  ⟨AlgEquiv.refl, rfl, fun _ => by simp, ⟨0,by simp⟩,⟨0,by simp⟩⟩

theorem Jet.add (hn : 0 < n) {Z T Z' T' : Ambient k}
    (h : Jet n Z T) (h' : Jet n Z' T') : Jet n (Z+Z') (T+T') := by
  obtain ⟨e,he,ha,⟨u,hu⟩,v,hv⟩ := h
  obtain ⟨g,hg,hb,⟨a,ha'⟩,b,hb'⟩ := h'
  have H (i : Fin 4) (U V s r : Ambient k)
      (hs : e (X i) = X i + X 0^n*(U+X 0*s))
      (hr : g (X i) = X i + X 0^n*(V+X 0*r)) :
      ∃ w, (e.trans g) (X i) = X i + X 0^n*(U+V+X 0*w) := by
    obtain ⟨c,hc⟩ := (dvd_pow_self _ hn.ne').trans (hb U)
    refine ⟨r+g s+c,?_⟩
    rw [AlgEquiv.trans_apply,hs,map_add,map_mul,map_pow,map_add,map_mul,hg,hr]
    linear_combination X 0^n * hc
  refine ⟨e.trans g,by rw [AlgEquiv.trans_apply,he,hg],?_,H 2 Z Z' u a hu ha',H 3 T T' v b hv hb'⟩
  intro f
  simpa only [AlgEquiv.trans_apply,sub_add_sub_cancel] using dvd_add (hb (e f)) (ha f)

def shift (n : ℕ) (Y Z T : Ambient k) : Ambient k →ₐ[k] Ambient k :=
  aeval ![X 0, X 1+X 0^n*Y, X 2+X 0^n*Z, X 3+X 0^n*T]

@[simp] theorem shift_x (n : ℕ) (Y Z T : Ambient k) :
    shift n Y Z T (X 0) = X 0 := aeval_X _ _
@[simp] theorem shift_y (n : ℕ) (Y Z T : Ambient k) :
    shift n Y Z T (X 1) = X 1+X 0^n*Y := aeval_X _ _
@[simp] theorem shift_z (n : ℕ) (Y Z T : Ambient k) :
    shift n Y Z T (X 2) = X 2+X 0^n*Z := aeval_X _ _
@[simp] theorem shift_t (n : ℕ) (Y Z T : Ambient k) :
    shift n Y Z T (X 3) = X 3+X 0^n*T := aeval_X _ _

theorem congr_generators {A : Type*} [CommRing A] [Algebra k A] {σ : Type*}
    (e g : MvPolynomial σ k →ₐ[k] A) {r : A}
    (h : ∀ i, r ∣ e (X i)-g (X i)) (f : MvPolynomial σ k) : r ∣ e f-g f := by
  let π := Ideal.Quotient.mkₐ k (Ideal.span {r})
  have he : π.comp e = π.comp g := by
    apply MvPolynomial.algHom_ext
    intro i
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i))
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (DFunLike.congr_fun he f))

theorem shift_congr (n : ℕ) (Y Z T f : Ambient k) : X 0^n ∣ shift n Y Z T f - f := by
  apply congr_generators (shift n Y Z T) (AlgHom.id k _) _ f
  intro i
  fin_cases i <;> simp

theorem shift_comp {Y Z T Y' Z' T' : Ambient k}
    (hy : shift n Y Z T Y' = -Y) (hz : shift n Y Z T Z' = -Z)
    (ht : shift n Y Z T T' = -T) :
    (shift n Y Z T).comp (shift n Y' Z' T') = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [hy,hz,ht]

theorem Jet.shear {Y Z T : Ambient k}
    (h : ∀ c : k, let g := shift n (c • Y) (c • Z) (c • T)
                  g Y = Y ∧ g Z = Z ∧ g T = T) :
    Jet n Z T := by
  have H := h 1
  have H' := h (-1)
  simp only [one_smul,neg_smul] at H H'
  let e := AlgEquiv.ofAlgHom (shift n Y Z T) (shift n (-Y) (-Z) (-T))
    (shift_comp (by rw [map_neg,H.1]) (by rw [map_neg,H.2.1]) (by rw [map_neg,H.2.2]))
    (shift_comp (by rw [H'.1,neg_neg]) (by rw [H'.2.1,neg_neg]) (by rw [H'.2.2,neg_neg]))
  exact ⟨e,shift_x _ _ _ _,shift_congr n Y Z T,⟨0,by simp [e]⟩,⟨0,by simp [e]⟩⟩

end KorasRussell.Deformations
