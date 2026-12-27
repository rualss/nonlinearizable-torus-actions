module

public import KorasRussell.CyclicCovers.Curves.ReduceNorm
public import KorasRussell.CyclicCovers.Splitting.Geometry
public import KorasRussell.Discriminant.Splitting

/-! # The leading coefficient and the square class at a root -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Curves

variable {L : Type*} [Field L] [CharZero L] {a c b : L}

theorem delta_nonsquare (ha : a ≠ 0) {z : L}
    (hp : Prime (quadratic a c b - C z)) : ¬ IsSquare (eval z (delta a c b)) := by
  rintro ⟨v,hv⟩
  rw [delta,eval_add,eval_mul,eval_C,eval_X,eval_C,← sq] at hv
  have he : (centred a c - C v) * (centred a c + C v) =
      C (4*a) * (quadratic a c b - C z) := by
    rw [mul_comm,← sq_sub_sq,← map_pow,← hv,centred,quadratic]
    simp only [map_add,map_sub,map_mul,map_ofNat,map_pow]
    ring
  have hd : (centred a c).natDegree = 1 := natDegree_linear (mul_ne_zero two_ne_zero ha)
  have hg : (quadratic a c b - C z).natDegree = 2 := by
    rw [natDegree_sub_C,quadratic,natDegree_quadratic ha]
  have hv₁ : (centred a c - C v).natDegree = 1 := by rw [natDegree_sub_C,hd]
  have hv₂ : (centred a c + C v).natDegree = 1 := by rw [natDegree_add_C,hd]
  have H := hp.dvd_or_dvd (show _ ∣ (centred a c - C v) * (centred a c + C v)
    from ⟨C (4*a),by rw [he,mul_comm]⟩)
  rcases H with h|h
  · have := natDegree_le_of_dvd h (ne_zero_of_natDegree_gt
      (show 0 < (centred a c - C v).natDegree from by rw [hv₁];decide))
    omega
  · have := natDegree_le_of_dvd h (ne_zero_of_natDegree_gt
      (show 0 < (centred a c + C v).natDegree from by rw [hv₂];decide))
    omega

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra K L] {P : K[X]} {A B : L[X]}

theorem leading_square (ha : a ≠ 0) {v : L} (hv : v ≠ 0)
    (hpos : 0 < P.natDegree)
    (he : P.map (algebraMap K L) * A^2 - delta a c b * B^2 = C v) :
    IsSquare a := by
  have hb : B ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root P (by
      simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hpos.ne')
    have H := congrArg (eval (algebraMap K L z)) he
    rw [h,zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero,sub_zero,eval_mul,eval_map,
      eval₂_at_apply,hz.eq_zero,map_zero,zero_mul,eval_C] at H
    exact hv H.symm
  have hd := delta_degree (c := c) (b := b) ha
  have hd₀ := ne_zero_of_natDegree_gt (show 0 < (delta a c b).natDegree from by rw [hd];decide)
  have hlt : (C v).natDegree < (delta a c b * B^2).natDegree := by
    rw [natDegree_C,natDegree_mul hd₀ (pow_ne_zero _ hb),hd]
    omega
  have H := congrArg leadingCoeff (sub_eq_iff_eq_add.mp he)
  rw [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_map_of_injective (algebraMap K L).injective,
    leadingCoeff_add_of_degree_lt (degree_lt_degree hlt),leadingCoeff_mul,
    leadingCoeff_pow,delta,leadingCoeff_linear (mul_ne_zero (by norm_num) ha)] at H
  have hl := leadingCoeff_ne_zero.mpr hb
  have hh : IsSquare (a * (2 * B.leadingCoeff)^2) := by
    rw [show a * (2 * B.leadingCoeff)^2 = 4*a*B.leadingCoeff^2 by ring,← H]
    exact (scalar_square _).mul (by rw [sq];exact ⟨_,rfl⟩)
  obtain ⟨z,hz⟩ := hh
  exact Discriminant.square_of_sq_mul (mul_ne_zero two_ne_zero hl)
    (show z^2 = _ from by rw [hz,sq])

omit [CharZero L] in
theorem root_square_class {D : L[X]} {u z : K} {f : L} (hu : u ≠ 0)
    (he : P.map (algebraMap K L) * A^2 - D * B^2 = C (algebraMap K L u * f))
    (hz : P.IsRoot z) : IsSquare (f * eval (algebraMap K L z) D) := by
  let x := algebraMap K L z
  have H := congrArg (eval x) he
  rw [eval_sub,eval_mul,eval_map,eval₂_at_apply,hz.eq_zero,map_zero,zero_mul,zero_sub,
    eval_mul,eval_pow,eval_C] at H
  have H' : (f * eval x D) * algebraMap K L (-u) = (eval x D * eval x B)^2 := by
    rw [map_neg]
    linear_combination eval x D * H
  have hn := (map_eq_zero_iff _ (algebraMap K L).injective).not.mpr (neg_ne_zero.mpr hu)
  have hs : IsSquare ((f * eval x D) * algebraMap K L (-u)) :=
    ⟨_,H'.trans (sq _)⟩
  simpa only [mul_div_cancel_right₀ _ hn] using hs.div (scalar_square (-u))

variable {T : Type*} [CommRing T] [IsDomain T] [IsIntegrallyClosed T] [Algebra K T]

omit [IsAlgClosed K] in
theorem detect_prime [DecompositionMonoid T] {a b c f A D A₀ c₀ : T} (hf : Prime f) (ha : a = A^2) (hA : A ≠ 0)
    (hD : A = D * A₀) (hc : c = D * c₀) (z : K)
    (hp : Prime (c₀^2 - 4*A₀^2*(b-algebraMap K T z)))
    (hs : let j := algebraMap T (FractionRing T)
          IsSquare (j f * eval (algebraMap K (FractionRing T) z) (delta (j a) (j c) (j b)))) :
    Associated f (c₀^2 - 4*A₀^2*(b-algebraMap K T z)) := by
  let L := FractionRing T
  let j := algebraMap T L
  let H := c₀^2 - 4*A₀^2*(b-algebraMap K T z)
  have he : j (f*H*D^2) = j f * eval (algebraMap K L z) (delta (j a) (j c) (j b)) := by
    unfold H j
    rw [ha,hD,hc,delta,eval_add,eval_mul,eval_X,eval_C,eval_C,
      IsScalarTower.algebraMap_apply K T L]
    simp only [map_mul,map_sub,map_pow,map_ofNat]
    ring
  have hsq : IsSquare (f*H*D^2) := Discriminant.square_of_fraction (by rw [he];exact hs)
  have hn : D ≠ 0 := left_ne_zero_of_mul (hD ▸ hA)
  obtain ⟨v,hv⟩ := hsq
  exact hf.squarefree.associated_of_isSquare_mul hp.squarefree
    (Discriminant.square_of_sq_mul hn (show v^2 = _ from by rw [hv,sq]))

end KorasRussell.PolynomialCover.Curves
