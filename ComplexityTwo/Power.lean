module

public import ComplexityTwo.Rows

/-!
The full power lemma, for any ring presented as a quotient of a domain
containing a square root of -1. Only paths in the localization of the
presenting domain are used. No homotopy invariance of all rows over B.
-/
@[expose] public section

namespace ComplexityTwo.Rows
noncomputable section
open Matrix Polynomial Finset

variable {A B S Q : Type*} [CommRing A] [CommRing B] [CommRing S] [Group Q]
variable {a b c d : S}

theorem coprime_det (h : a * d - b * c = 1) : IsCoprime a b :=
  ⟨d, -c, by linear_combination h⟩

/-- Two paths of §5 can be run simultaneously. This is the Bézout check
over the polynomial ring itself, with no passage to geometric points. -/
theorem first_coprime (h : a * d - b * c = 1) (l m : S) (j : ℕ) :
    IsCoprime (a - b * c * (1 + a * l) * (1 + a * m))
      (a ^ j * b * (1 + a * m)) := by
  let u := a - b * c * (1 + a * l) * (1 + a * m)
  have ha : IsCoprime u a := by
    refine ⟨1, d - 1 + b*c*(l + m + a*l*m), ?_⟩
    dsimp [u]
    linear_combination h
  have hb : IsCoprime u b := by
    have hu : u = a + b * (-c * (1 + a * l) * (1 + a * m)) := by dsimp [u]; ring
    rw [hu]
    exact (coprime_det h).add_mul_left_left _
  have hm : IsCoprime u (1 + a * m) := by
    have hu : u = a + (1 + a * m) * (-b * c * (1 + a * l)) := by dsimp [u]; ring
    rw [hu]
    exact (isCoprime_one_right.add_mul_left_right m).add_mul_left_left _
  exact (ha.pow_right.mul_right hb).mul_right hm

theorem last_coprime (h : a * d - b * c = 1) (s : S) (j : ℕ) :
    IsCoprime (a - s * b * c) (b ^ (j+1) * c ^ j) := by
  have he : IsCoprime a (b * c) := ⟨d, -1, by linear_combination h⟩
  have hu : IsCoprime (a - s * b * c) (b * c) := by
    rw [show a - s*b*c = a + (-s)*(b*c) by ring]
    exact he.add_mul_right_left _
  exact hu.of_mul_right_left.pow_right.mul_right hu.of_mul_right_right.pow_right

def geom (a d : S) (j : ℕ) := ∑ k ∈ range j, (a*d)^k

theorem geom_det (h : a * d - b * c = 1) (j : ℕ) :
    a ^ j * d ^ j - b * (c * geom a d j) = 1 := by
  rw [← mul_pow, ← mul_assoc, show b*c = a*d - 1 by linear_combination -h, geom, mul_geom_sum]
  ring

def stepMat (h : a * d - b * c = 1) (j : ℕ) :=
  mat (a ^ j) b (c * geom a d j) (d ^ j) (geom_det h j)

theorem step_first (h : a * d - b * c = 1) (j : ℕ) :
    (stepMat h (j+1) * (stepMat h j)⁻¹) 0 0 = a - b*c*geom a d j*(1-a) := by
  rw [entry_mul, Matrix.SpecialLinearGroup.SL2_inv_expl]
  change a ^ (j+1) * d ^ j + b * -(c * geom a d j) = _
  rw [pow_succ]
  linear_combination a * geom_det h j

theorem step_second (h : a * d - b * c = 1) (j : ℕ) :
    (stepMat h (j+1) * (stepMat h j)⁻¹) 0 1 = a ^ j * b * (1-a) := by
  rw [entry_mul, Matrix.SpecialLinearGroup.SL2_inv_expl]
  change a ^ (j+1) * -b + b * a ^ j = _
  rw [pow_succ]
  ring

variable (q : SL S →* Q)

theorem first_path (p : Paths q) (h : a * d - b * c = 1) (j : ℕ) :
    row q (a - b*c*geom a d (j+1)*(1-a)) (a ^ (j+1) * b * (1-a)) =
    row q (a - b*c) (a ^ (j+1) * b) := by
  have he : C a * C d - C b * C c = (1 : S[X]) := by
    rw [← map_mul, ← map_mul, ← map_sub, h, map_one]
  have hp := row_path q p (first_coprime he (X * C (d * geom a d j)) (-X) (j+1))
  have hg : geom a d (j+1) = 1 + a * (d * geom a d j) := by
    rw [geom, geom_sum_succ, geom]
    ring
  rw [hg]
  simpa only [eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X, eval_one,
    mul_one, one_mul, neg_zero, zero_mul, mul_zero, add_zero, mul_neg_one, sub_eq_add_neg] using hp

theorem last_path (p : Paths q) (h : a * d - b * c = 1) (j : ℕ) :
    row q (a-b*c) (b^(j+1)*c^j) = row q a (b^(j+1)*c^j) := by
  have he : C a * C d - C b * C c = (1 : S[X]) := by
    rw [← map_mul, ← map_mul, ← map_sub, h, map_one]
  have hp := row_path q p (last_coprime he X j)
  simpa only [eval_sub, eval_mul, eval_pow, eval_C, eval_X,
    one_mul, zero_mul, sub_zero] using hp

theorem reduce_step (p : Paths q) (h : a * d - b * c = 1)
    {i : S} (hi : i ^ 2 = -1) (j : ℕ) :
    row q (a - b*c) (a ^ j * b) = row q a b := by
  have e := elem_of_paths q p
  have hb : IsCoprime (a - b * c) b := by
    rw [show a - b*c = a + b*(-c) by ring]
    exact (coprime_det h).add_mul_left_left _
  have ha : IsCoprime (a - b * c) a := ⟨1, d-1, by linear_combination h⟩
  have hc : IsCoprime (a - b*c) (a ^ j * b) := ha.pow_right.mul_right hb
  have hdiv : a - b*c ∣ b^(j+1)*c^j - a^j*b := by
    obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow a (b*c) j
    refine ⟨-w*b, ?_⟩
    rw [pow_succ, ← show (b*c)^j*b = b^j*b*c^j by rw [mul_pow]; ring]
    linear_combination -b * hw
  have hu : i^j * (-i)^j = 1 := by
    rw [← mul_pow, mul_neg, ← pow_two, hi, neg_neg, one_pow]
  have hd : a ∣ b^(j+1)*c^j - b*(i^j)^2 := by
    obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (b*c) (-1) j
    refine ⟨b * d * w, ?_⟩
    rw [pow_succ, ← pow_mul, Nat.mul_comm j 2, pow_mul, hi]
    rw [show b^j*b*c^j = b*(b*c)^j by rw [mul_pow]; ring]
    linear_combination b * hw - b * w * h
  have he : IsCoprime a (b*(i^j)^2) := by
    have hui : IsCoprime a (i ^ j) := ⟨0, (-i)^j, by rw [zero_mul, zero_add, mul_comm, hu]⟩
    exact (coprime_det h).mul_right hui.pow_right
  rw [← change_right q e hc hdiv, last_path q p h j, change_right q e he hd,
    square_right q e (coprime_det h) hu]

theorem power_aux (p : Paths q) (h : a * d - b * c = 1)
    {i : S} (hi : i ^ 2 = -1) (j : ℕ) :
    row q (a ^ (j+1)) b = row q a b ^ (j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let M := stepMat h (j+1)
    let N := stepMat h (j+1+1)
    have e := elem_of_paths q p
    have he : q N * (q M)⁻¹ = row q a b := by
      rw [← map_inv, ← map_mul, ← row_eval q e]
      dsimp only [N, M]
      rw [step_first, step_second, first_path q p h, reduce_step q p h hi]
    have hn : row q (a ^ (j+1+1)) b = q N := row_eval q e N
    have hm : row q (a ^ (j+1)) b = q M := row_eval q e M
    rw [hn, mul_inv_eq_iff_eq_mul.mp he, ← hm, ih, pow_succ' _ (j+1)]

variable (f : A →+* B)

/-- Elementary matrices always belong to the normal core. -/
theorem projection_elementary (hf : Function.Surjective f) : Elementary (projection f) := by
  intro v
  obtain ⟨a, rfl⟩ := hf v
  constructor
  · apply (QuotientGroup.eq_one_iff (N := (sl f).range.normalCore) _).mpr
    intro Y
    choose D' hD' using (fun i j => hf (Y i j))
    let D : Mat A := Matrix.of D'
    have hD : f.mapMatrix D = Y.val := Matrix.ext (fun i j => hD' i j)
    have hd : f D.det = 1 := by rw [RingHom.map_det, hD]; exact Y.property
    apply MonoidHom.mem_range.mpr
    apply conjugate_lift f D !![0,0;a,0] _ _ hD
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [lo, mat, hd]
    · simp [Matrix.det_fin_two]
  · apply (QuotientGroup.eq_one_iff (N := (sl f).range.normalCore) _).mpr
    intro Y
    choose D' hD' using (fun i j => hf (Y i j))
    let D : Mat A := Matrix.of D'
    have hD : f.mapMatrix D = Y.val := Matrix.ext (fun i j => hD' i j)
    have hd : f D.det = 1 := by rw [RingHom.map_det, hD]; exact Y.property
    apply MonoidHom.mem_range.mpr
    apply conjugate_lift f D !![0,a;0,0] _ _ hD
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [up, mat, hd]
    · simp [Matrix.det_fin_two]

theorem power_left [IsDomain A] [Nontrivial B] (hf : Function.Surjective f)
    {i : A} (hi : i ^ 2 = -1) {u v : B} (h : IsCoprime u v) (j : ℕ) :
    row (projection f) (u ^ (j+1)) v = row (projection f) u v ^ (j+1) := by
  obtain ⟨M, rfl, rfl⟩ := h.exists_SL2_row 0
  obtain ⟨Δ, hΔ, h1, g, G, hg, he⟩ := lift_matrix f hf M
  let q := (projection f).comp (sl g)
  have hp : Paths q := path f hf Δ hΔ h1 g hg
  have hi' : (algebraMap A (Localization.Away Δ) i) ^ 2 = -1 := by
    rw [← map_pow, hi, map_neg, map_one]
  have hpw := power_aux q hp (det G) hi' j
  have e := projection_elementary f hf
  have eg := elem_of_paths q hp
  rw [row_map g _ e eg (G.isCoprime_row 0).pow_left, row_map g _ e eg (G.isCoprime_row 0),
    map_pow, ← sl_entry g G, ← sl_entry g G, he] at hpw
  exact hpw

theorem power_right [IsDomain A] [Nontrivial B] (hf : Function.Surjective f)
    {i : A} (hi : i ^ 2 = -1) {u v : B} (h : IsCoprime u v) (j : ℕ) :
    row (projection f) u (v ^ (j+1)) = row (projection f) u v ^ (j+1) := by
  have hi' : f i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have e := projection_elementary f hf
  rw [row_swap _ e h.symm.pow_left hi', power_left _ hf hi h.symm, row_swap _ e h hi']

end
end ComplexityTwo.Rows
