module

public import KorasRussell.CyclicCovers.Curves.SpecializedNorm

/-! # Even and odd parts with respect to the centre of a quadratic -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Curves

variable {L : Type*} [Field L] [CharZero L]

def quadratic (a c b : L) : L[X] := C a * X^2 + C c * X + C b

def centred (a c : L) : L[X] := C (2*a) * X + C c

def delta (a c b : L) : L[X] := C (4*a) * X + C (c^2 - 4*a*b)

variable {a c b : L}

omit [CharZero L] in
theorem centred_sq : (delta a c b).comp (quadratic a c b) = centred a c ^ 2 := by
  rw [delta,mul_comm (C (4*a)),add_comp,mul_comp,X_comp,C_comp,C_comp,centred,quadratic]
  simp only [map_sub,map_mul,map_pow,map_ofNat]
  ring

theorem delta_degree (ha : a ≠ 0) : (delta a c b).natDegree = 1 :=
  natDegree_linear (mul_ne_zero (by norm_num) ha)

theorem centred_expansion (ha : a ≠ 0) (M : L[X]) :
    ∃ U V : L[X], M = U.comp (quadratic a c b) + centred a c * V.comp (quadratic a c b) := by
  let g := quadratic a c b
  let W := centred a c
  let D := delta a c b
  let i := (2*a)⁻¹
  have he : X = C i * (W - C c) := by
    rw [show W = C (2*a)*X + C c from rfl,add_sub_cancel_right,
      ← mul_assoc,← map_mul,inv_mul_cancel₀ (mul_ne_zero two_ne_zero ha),map_one,one_mul]
  change ∃ U V : L[X], M = U.comp g + W * V.comp g
  induction M using Polynomial.induction_on with
  | C x => exact ⟨C x,0,by rw [C_comp,zero_comp,mul_zero,add_zero]⟩
  | add A B hA hB =>
    obtain ⟨U,V,hU⟩ := hA
    obtain ⟨Y,Z,hY⟩ := hB
    exact ⟨U+Y,V+Z,by rw [hU,hY,add_comp,add_comp];ring⟩
  | monomial n x h =>
    obtain ⟨U,V,hU⟩ := h
    refine ⟨C i * (D*V-C c*U), C i * (U-C c*V), ?_⟩
    rw [pow_succ,← mul_assoc,hU]
    simp only [mul_comp,sub_comp,C_comp,show D.comp g = W^2 from centred_sq]
    rw [he]
    ring

omit [CharZero L] in
theorem comp_injective {g : L[X]} (hg : 0 < g.natDegree) :
    Function.Injective (fun U : L[X] ↦ U.comp g) := by
  have ht := Polynomial.transcendental g hg.ne'
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hg)))
  simpa only [comp_eq_aeval] using transcendental_iff_injective.mp ht

theorem centred_unique (ha : a ≠ 0) {U V H : L[X]}
    (h : U.comp (quadratic a c b) + centred a c * V.comp (quadratic a c b) =
      H.comp (quadratic a c b)) :
    U = H ∧ V = 0 := by
  let g := quadratic a c b
  let W := centred a c
  have hg : g.natDegree = 2 := natDegree_quadratic ha
  have hW : W.natDegree = 1 := natDegree_linear (mul_ne_zero two_ne_zero ha)
  have hi := comp_injective (g := g) (by rw [hg]; decide)
  have he : (H-U).comp g = W * V.comp g := by
    rw [sub_comp]
    exact sub_eq_of_eq_add' h.symm
  have hv : V = 0 := by
    by_contra hn
    have hvn : V.comp g ≠ 0 := fun h ↦ hn (hi (h.trans zero_comp.symm))
    have hw : W ≠ 0 := ne_zero_of_natDegree_gt (show 0 < W.natDegree from by rw [hW];decide)
    have hd := congrArg natDegree he
    rw [natDegree_mul hw hvn,natDegree_comp,natDegree_comp,hg,hW] at hd
    omega
  rw [hv,zero_comp,mul_zero,add_zero] at h
  exact ⟨hi h,hv⟩

/-- Separating the two parities of a binary norm. -/
theorem separate_norm (ha : a ≠ 0) {M N P H : L[X]}
    (h : M^2 - P.comp (quadratic a c b) * N^2 = H.comp (quadratic a c b)) :
    ∃ U V A B : L[X], U * A = P * V * B ∧
      (U^2 - P * V^2) + delta a c b * (A^2 - P * B^2) = H := by
  obtain ⟨U,A,hM⟩ := centred_expansion (c := c) (b := b) ha M
  obtain ⟨V,B,hN⟩ := centred_expansion (c := c) (b := b) ha N
  let g := quadratic a c b
  let W := centred a c
  let D := delta a c b
  have he : ((U^2 - P * V^2) + D * (A^2 - P * B^2)).comp g +
      W * (C 2 * (U*A-P*V*B)).comp g = H.comp g := by
    change M^2 - P.comp g * N^2 = H.comp g at h
    change M = U.comp g + W * A.comp g at hM
    change N = V.comp g + W * B.comp g at hN
    rw [← h,hM,hN]
    simp only [add_comp,sub_comp,mul_comp,pow_comp,C_comp,
      show D.comp g = W^2 from centred_sq]
    rw [map_ofNat]
    ring
  obtain ⟨h₀,h₁⟩ := centred_unique ha he
  rw [mul_eq_zero,or_iff_right (C_ne_zero.mpr two_ne_zero),sub_eq_zero] at h₁
  exact ⟨U,V,A,B,h₁,h₀⟩

end KorasRussell.PolynomialCover.Curves
