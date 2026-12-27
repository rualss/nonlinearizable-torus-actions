module

public import KorasRussell.CyclicCovers.Curves.IsolateNorm

/-!
# Reduction of the scalar right hand side

Cancel common scalar roots. Every remaining scalar zero of the norm must
be a zero of the squarefree radicand. The converse follows because the
vertical prime is not a square in the coefficient field.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Curves

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {M N D : L[X]} {h : K[X]} {f : L}

theorem cancel_scalar_roots (hf : f ≠ 0) (hh : h ≠ 0)
    (he : M^2 - D*N^2 = h.map (algebraMap K L) * C f) :
    ∃ (U V : L[X]) (H : K[X]), H ≠ 0 ∧ U^2 - D*V^2 = H.map (algebraMap K L) * C f ∧
      ∀ a : K, eval (algebraMap K L a) U = 0 → eval (algebraMap K L a) V ≠ 0 := by
  induction hd : h.natDegree using Nat.strong_induction_on generalizing M N h with
  | ind n ih =>
    by_cases H : ∀ a : K, eval (algebraMap K L a) M = 0 → eval (algebraMap K L a) N ≠ 0
    · exact ⟨M,N,h,hh,he,H⟩
    push Not at H
    obtain ⟨a,hM,hN⟩ := H
    let x := algebraMap K L a
    obtain ⟨U,hU⟩ := dvd_iff_isRoot.mpr hM
    obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr hN
    have H₀ : (X-C x)^2 * (U^2-D*V^2) = h.map (algebraMap K L) * C f := by
      rw [← he,hU,hV]
      unfold x
      ring
    have hdiv : (X-C a)^2 ∣ h := by
      rw [← Polynomial.map_dvd_map (algebraMap K L) (algebraMap K L).injective
        ((monic_X_sub_C a).pow 2), Polynomial.map_pow,Polynomial.map_sub,map_X,map_C]
      exact ((isUnit_iff_ne_zero.mpr hf).map C).dvd_mul_right.mp ⟨_,H₀.symm⟩
    obtain ⟨g,hg⟩ := hdiv
    have hg₀ := right_ne_zero_of_mul (hg ▸ hh)
    have hlt : g.natDegree < n := by
      rw [← hd,hg,natDegree_mul (pow_ne_zero _ (prime_X_sub_C _).ne_zero) hg₀,
        natDegree_pow,natDegree_X_sub_C]
      omega
    rw [hg,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,mul_assoc]
      at H₀
    exact ih _ hlt hg₀ (mul_left_cancel₀ (pow_ne_zero _ (prime_X_sub_C x).ne_zero) H₀) rfl

variable [IsAlgClosed K] [CharZero K] {P : K[X]}

theorem norm_contains (hp : Squarefree P) (hf : ¬ IsSquare f) (hh : h ≠ 0)
    (he : M^2 - P.map (algebraMap K L) * D * N^2 = h.map (algebraMap K L) * C f) :
    P ∣ h ∧ P.map (algebraMap K L) ∣ M := by
  have hs := PerfectField.separable_iff_squarefree.mpr hp
  have hd : P ∣ h := by
    rw [IsAlgClosed.dvd_iff_roots_le_roots hp.ne_zero hh, Multiset.le_iff_subset (nodup_roots hs)]
    intro a ha
    have ha' := (isRoot_of_mem_roots ha).eq_zero
    rw [mem_roots hh,IsRoot.def]
    by_contra hn
    have H := congrArg (eval (algebraMap K L a)) he
    rw [eval_sub,eval_pow,eval_mul,eval_mul,eval_map,eval₂_at_apply,ha',map_zero,zero_mul,
      zero_mul,sub_zero,eval_mul,eval_map,eval₂_at_apply,eval_C,mul_comm _ f] at H
    have hf' : f ≠ 0 := fun h ↦ hf ⟨0,by rw [h,zero_mul]⟩
    exact hf (square_of_scalar_mul H.symm
      (H.symm ▸ mul_ne_zero hf' ((map_eq_zero_iff _ (algebraMap K L).injective).not.mpr hn))
      (by rw [sq];exact ⟨_,rfl⟩))
  refine ⟨hd,(hs.map.squarefree.dvd_pow_iff_dvd (two_ne_zero : (2 : ℕ) ≠ 0)).mp ?_⟩
  rw [sub_eq_iff_eq_add.mp he]
  exact dvd_add (dvd_mul_of_dvd_left (Polynomial.map_dvd _ hd) _)
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

omit [CharZero K] in
theorem residual_constant (hD : ∀ a : K, ¬ IsSquare (eval (algebraMap K L a) D))
    (hcop : ∀ a : K, eval (algebraMap K L a) (P.map (algebraMap K L) * M) = 0 →
      eval (algebraMap K L a) N ≠ 0)
    (he : P.map (algebraMap K L) * M^2 - D * N^2 =
      h.map (algebraMap K L) * C f) : h.natDegree = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root h (by
    simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hn)
  let x := algebraMap K L a
  have H := congrArg (eval x) he
  rw [eval_sub,eval_mul,eval_pow,eval_mul,eval_pow,eval_mul,eval_map (p := h),eval₂_at_apply,ha.eq_zero,
    map_zero,zero_mul,sub_eq_zero] at H
  have hn' : eval x N ≠ 0 := by
    intro hy
    rw [hy,sq (0 : L),zero_mul,mul_zero] at H
    apply hcop a _ hy
    rw [eval_mul]
    exact (mul_eq_zero.mp H).elim (fun h ↦ mul_eq_zero_of_left h _)
      (fun h ↦ mul_eq_zero_of_right _ (eq_zero_of_pow_eq_zero h))
  have hs : IsSquare (eval x (P.map (algebraMap K L))) := by
    rw [eval_map,eval₂_at_apply]
    exact scalar_square _
  apply hD a
  have hsq : IsSquare (eval x D * eval x N ^ 2) := H ▸ hs.mul (by rw [sq]; exact ⟨_,rfl⟩)
  simpa only [mul_div_cancel_right₀ _ (pow_ne_zero _ hn')] using
    hsq.div (show IsSquare (eval x N ^ 2) from by rw [sq]; exact ⟨_,rfl⟩)

theorem reduce_norm (hD : ∀ a : K, ¬ IsSquare (eval (algebraMap K L a) D))
    (hf : ¬ IsSquare f) (hp : Squarefree P) (hh : h ≠ 0)
    (he : M^2 - P.map (algebraMap K L) * D * N^2 = h.map (algebraMap K L) * C f) :
    ∃ (A B : L[X]) (c : K), c ≠ 0 ∧
      P.map (algebraMap K L) * A^2 - D * B^2 = C (algebraMap K L c * f) := by
  have hf' : f ≠ 0 := fun h ↦ hf ⟨0,by rw [h,zero_mul]⟩
  obtain ⟨U,V,H,hH,hUV,hcop⟩ := cancel_scalar_roots hf' hh he
  obtain ⟨⟨G,hG⟩,⟨A,hA⟩⟩ := norm_contains hp hf hH hUV
  have hP : P.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hp.ne_zero
  have he' : P.map (algebraMap K L) * A^2 - D * V^2 = G.map (algebraMap K L) * C f := by
    apply mul_left_cancel₀ hP
    rw [hA,hG,Polynomial.map_mul,mul_pow] at hUV
    linear_combination hUV
  rw [hA] at hcop
  have hdeg := residual_constant hD hcop he'
  have hn : G ≠ 0 := right_ne_zero_of_mul (hG ▸ hH)
  refine ⟨A,V,G.coeff 0,fun h ↦ hn ?_,?_⟩
  · rw [eq_C_of_natDegree_eq_zero hdeg,h,map_zero]
  · rw [he',eq_C_of_natDegree_eq_zero hdeg,map_C,map_mul,coeff_C_zero]

/-- Every solution of the original norm equation descends to an equation
with constant right hand side and separated radicands. -/
theorem centred_norm {a c b : L} (ha : a ≠ 0)
    (hD : ∀ z : K, ¬ IsSquare (eval (algebraMap K L z) (delta a c b)))
    (hf : ¬ IsSquare f) (hp : Squarefree P) (hpos : 0 < P.natDegree) (hh : h ≠ 0)
    (he : M^2 - aeval (quadratic a c b) P * N^2 = aeval (quadratic a c b) h * C f) :
    ∃ (A B : L[X]) (u : K), u ≠ 0 ∧
      P.map (algebraMap K L) * A^2 - delta a c b * B^2 = C (algebraMap K L u * f) := by
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  let g := quadratic a c b
  have H : M^2 - (P.map (algebraMap K L)).comp g * N^2 =
      (h.map (algebraMap K L) * C f).comp g := by
    rw [mul_comp,C_comp,comp_eq_aeval,comp_eq_aeval,aeval_map_algebraMap,aeval_map_algebraMap]
    exact he
  obtain ⟨U,V,A,B,h₁,h₂⟩ := separate_norm ha H
  have hd : 0 < (delta a c b).natDegree := by rw [delta_degree ha];decide
  obtain ⟨M',N',h',hh',he'⟩ := isolate_norm hd
    (fun z hz ↦ hD z ⟨0,by rw [hz,zero_mul]⟩) (fun h ↦ hf ⟨0,by rw [h,zero_mul]⟩)
    hp hpos hh h₁ h₂
  exact reduce_norm hD hf hp hh' he'

end KorasRussell.PolynomialCover.Curves
