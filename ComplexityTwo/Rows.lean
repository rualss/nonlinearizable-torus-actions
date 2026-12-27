module

public import ComplexityTwo.Paths
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination

/-!
Rows and elementary changes in the normal-core quotient. The proofs are
organized to use homotopies only after lifting a matrix over B to A[1/Δ].
-/
@[expose] public section

namespace ComplexityTwo.Rows
noncomputable section
open Matrix Polynomial

variable {A B S Q : Type*} [CommRing A] [CommRing B] [CommRing S] [Group Q]

def mat (a b c d : S) (h : a * d - b * c = 1) : SL S :=
  ⟨!![a, b; c, d], (Matrix.det_fin_two_of ..).trans h⟩

def lo (v : S) := mat 1 0 v 1 (by simp)
def up (v : S) := mat 1 v 0 1 (by simp)

theorem det (M : SL S) : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 :=
  (Matrix.det_fin_two M.val).symm.trans M.property

theorem entry_mul (M N : SL S) (i j) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

variable (q : SL S →* Q)

def Elementary : Prop := ∀ v, q (lo v) = 1 ∧ q (up v) = 1

def Paths : Prop := ∀ H : SL S[X],
  q (sl (evalRingHom 1) H) = q (sl (evalRingHom 0) H)

theorem sl_lo (g : S →+* B) (v : S) : sl g (lo v) = lo (g v) := by
  ext i j
  rw [sl_entry]
  fin_cases i <;> fin_cases j <;> simp [lo, mat]

theorem sl_up (g : S →+* B) (v : S) : sl g (up v) = up (g v) := by
  ext i j
  rw [sl_entry]
  fin_cases i <;> fin_cases j <;> simp [up, mat]

theorem lo_zero : lo (0 : S) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lo, mat]

theorem up_zero : up (0 : S) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [up, mat]

theorem elem_of_paths (p : Paths q) : Elementary q := by
  intro v
  have h (x : S) : (evalRingHom x) (C v * X) = v * x := by
    change eval x (C v * X) = _
    rw [eval_mul, eval_C, eval_X]
  constructor
  · have hs := p (lo (C v * X))
    rwa [sl_lo, sl_lo, h, h, mul_one, mul_zero, lo_zero, map_one] at hs
  · have hs := p (up (C v * X))
    rwa [sl_up, sl_up, h, h, mul_one, mul_zero, up_zero, map_one] at hs

/-- Lower transvections account for all ambiguities of a completion. -/
theorem same_row (e : Elementary q) (M N : SL S)
    (h₁ : M 0 0 = N 0 0) (h₂ : M 0 1 = N 0 1) : q M = q N := by
  let L := M * N⁻¹
  have ha : L 0 0 = 1 := by
    change (M * N⁻¹) 0 0 = 1
    rw [entry_mul, h₁, h₂]
    exact (entry_mul N N⁻¹ 0 0).symm.trans (by simp)
  have hb : L 0 1 = 0 := by
    change (M * N⁻¹) 0 1 = 0
    rw [entry_mul, h₁, h₂]
    exact (entry_mul N N⁻¹ 0 1).symm.trans (by simp)
  have hd := det L
  rw [ha, hb, one_mul, zero_mul, sub_zero] at hd
  have hl : L = lo (L 1 0) := by
    apply Subtype.ext
    exact (Matrix.eta_fin_two L.val).trans (by rw [ha, hb, hd]; rfl)
  have hq : q (M * N⁻¹) = 1 := (congrArg q hl).trans (e _).1
  rwa [map_mul, map_inv, mul_inv_eq_one] at hq

/-- Value off the unimodular locus is immaterial. -/
def row (a b : S) : Q := by
  classical
  exact if h : IsCoprime a b then q (h.exists_SL2_row 0).choose else 1

theorem row_eval (e : Elementary q) (M : SL S) :
    row q (M 0 0) (M 0 1) = q M := by
  have hc := M.isCoprime_row 0
  rw [row, dite_eq_left hc]
  exact same_row q e _ _ (hc.exists_SL2_row 0).choose_spec.1
    (hc.exists_SL2_row 0).choose_spec.2

theorem row_map (g : S →+* B) (r : SL B →* Q) (er : Elementary r)
    (eg : Elementary (r.comp (sl g))) {a b : S} (hab : IsCoprime a b) :
    row (r.comp (sl g)) a b = row r (g a) (g b) := by
  obtain ⟨M, rfl, rfl⟩ := hab.exists_SL2_row 0
  rw [row_eval _ eg, ← sl_entry g M, ← sl_entry g M, row_eval _ er]
  rfl

theorem row_path (p : Paths q) {u v : S[X]} (h : IsCoprime u v) :
    row q (eval 1 u) (eval 1 v) = row q (eval 0 u) (eval 0 v) := by
  obtain ⟨M, rfl, rfl⟩ := h.exists_SL2_row 0
  change row q (sl (evalRingHom 1) M 0 0) (sl (evalRingHom 1) M 0 1) =
    row q (sl (evalRingHom 0) M 0 0) (sl (evalRingHom 0) M 0 1)
  rw [row_eval _ (elem_of_paths _ p), row_eval _ (elem_of_paths _ p)]
  exact p M

variable {a b a' b' u v : S}

theorem right_action (e : Elementary q) (h : IsCoprime a b) (N : SL S) (hn : q N = 1) :
    row q (a * N 0 0 + b * N 1 0) (a * N 0 1 + b * N 1 1) = row q a b := by
  obtain ⟨M, rfl, rfl⟩ := h.exists_SL2_row 0
  rw [← entry_mul, ← entry_mul, row_eval q e, row_eval q e, map_mul, hn, mul_one]

theorem change_left (e : Elementary q) (h : IsCoprime a b) (d : b ∣ a' - a) :
    row q a' b = row q a b := by
  obtain ⟨v, hv⟩ := d
  rw [sub_eq_iff_eq_add.mp hv, add_comm]
  simpa [lo, mat] using right_action q e h (lo v) (e _).1

theorem change_right (e : Elementary q) (h : IsCoprime a b) (d : a ∣ b' - b) :
    row q a b' = row q a b := by
  obtain ⟨v, hv⟩ := d
  rw [sub_eq_iff_eq_add.mp hv]
  simpa [up, mat] using right_action q e h (up v) (e _).2

def turn (h : u * v = 1) := mat 0 u (-v) 0 (by simpa using h)
def diag (h : u * v = 1) := mat u 0 0 v (by simpa using h)

theorem turn_trivial (e : Elementary q) (h : u * v = 1) : q (turn h) = 1 := by
  have ht : turn h = up u * lo (-v) * up u := by
    ext j k
    simp only [entry_mul]
    fin_cases j <;> fin_cases k <;> simp [turn, up, lo, mat, h, mul_comm v u]
  rw [ht, map_mul, map_mul, (e _).2, (e _).1, one_mul, one_mul]

theorem diag_trivial (e : Elementary q) (h : u * v = 1) : q (diag h) = 1 := by
  have h' : (-1 : S) * -1 = 1 := by simp
  have he : diag h = turn h * turn h' := by
    ext j k
    rw [entry_mul]
    fin_cases j <;> fin_cases k <;> simp [diag, turn, mat]
  rw [he, map_mul, turn_trivial q e, turn_trivial q e, one_mul]

theorem row_diag (e : Elementary q) (h : IsCoprime a b) (hu : u * v = 1) :
    row q (a * u) (b * v) = row q a b := by
  simpa [diag, mat] using right_action q e h (diag hu) (diag_trivial q e hu)

theorem square_left (e : Elementary q) (h : IsCoprime a b) (hu : u * v = 1) :
    row q (a * u ^ 2) b = row q a b := by
  obtain ⟨M, rfl, rfl⟩ := h.exists_SL2_row 0
  let N := diag hu * M * diag hu
  have h₀ : N 0 0 = M 0 0 * u ^ 2 := by
    simp only [N, entry_mul]
    simp [diag, mat]
    ring
  have h₁ : N 0 1 = M 0 1 := by
    simp only [N, entry_mul]
    simp [diag, mat]
    linear_combination M 0 1 * hu
  rw [row_eval q e M, ← h₀, ← h₁, row_eval q e]
  simp only [N, map_mul, diag_trivial q e hu, one_mul, mul_one]

theorem turn_row (e : Elementary q) (h : IsCoprime a b) : row q (-b) a = row q a b := by
  have h' : (1 : S) * 1 = 1 := by simp
  simpa [turn, mat] using right_action q e h (turn h') (turn_trivial q e h')

theorem square_right (e : Elementary q) (h : IsCoprime a b) (hu : u * v = 1) :
    row q a (b * u ^ 2) = row q a b := by
  have hc : IsCoprime a u := ⟨0, v, by rw [zero_mul, zero_add, mul_comm, hu]⟩
  rw [← turn_row q e (h.mul_right hc.pow_right), ← neg_mul, square_left q e h.symm.neg_left hu,
    turn_row q e h]

theorem row_swap (e : Elementary q) (h : IsCoprime a b) {i : S} (hi : i ^ 2 = -1) :
    row q b a = row q a b := by
  have hu : i * -i = 1 := by rw [mul_neg, ← pow_two, hi, neg_neg]
  have hs := square_left q e h.symm hu
  rw [hi, mul_neg_one] at hs
  exact hs.symm.trans (turn_row q e h)

theorem invert_left (e : Elementary q) {i : S} (hi : i ^ 2 = -1)
    (h : b ∣ a * a' - 1) : row q a' b = (row q a b)⁻¹ := by
  obtain ⟨c, hc⟩ := h
  let M := mat a b c a' (by linear_combination hc)
  have he : row q a' (-b) = (row q a b)⁻¹ := by
    have hh := row_eval q e M⁻¹
    rw [map_inv, ← row_eval q e M] at hh
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl] at hh
    exact hh
  have hu : i * -i = 1 := by rw [mul_neg, ← pow_two, hi, neg_neg]
  have h' : IsCoprime a' b := ⟨a, -c, by linear_combination hc⟩
  have hs := square_right q e h' hu
  rw [hi, mul_neg_one] at hs
  exact hs.symm.trans he

end
end ComplexityTwo.Rows
