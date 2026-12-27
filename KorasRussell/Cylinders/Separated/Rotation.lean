module

public import KorasRussell.Cylinders.Separated.Horizontal

/-!
# Scalar rotations about a root

A monic scalar polynomial with just one root is a translated power.
For an exponent at least two there is a nonidentity rotation fixing
the power, preserving every ideal containing the translated variable
and acting trivially on the quotient.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]

omit [Algebra k T] in
theorem single_root [IsAlgClosed k] {c : k} {Q : k[X]} (hm : Q.Monic)
    (h : ∀ a : k, Q.eval a = 0 → a = c) : Q = (X-C c)^Q.natDegree := by
  have hs := IsAlgClosed.splits Q
  have hr : Q.roots = Multiset.replicate Q.natDegree c :=
    Multiset.eq_replicate.mpr ⟨hs.natDegree_eq_card_roots.symm,
      fun a ha => h a ((mem_roots hm.ne_zero).mp ha)⟩
  have he := hs.eq_prod_roots
  rw [hr, Multiset.map_replicate, Multiset.prod_replicate, hm.leadingCoeff, C_1, one_mul] at he
  exact he

omit [Algebra k T] in
theorem rotation_factor (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    {n : ℕ} (hn : 2 ≤ n) : ∃ ζ : k, ζ^n = 1 ∧ ζ ≠ 1 := by
  by_contra! h
  have hp : n ≠ 0 := by omega
  have he := single_root (c := (1 : k)) (monic_X_pow_sub_C 1 hp)
    (fun a ha => h a (by rwa [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at ha))
  rw [natDegree_X_pow_sub_C] at he
  have hd := congrArg (fun F : k[X] => (derivative F).eval 1) he
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, derivative_pow,
    mul_one, eval_mul, eval_pow, eval_sub, eval_X, eval_C, one_pow, sub_self,
    zero_pow (show n-1 ≠ 0 by omega), mul_zero] at hd
  exact (Nat.cast_ne_zero.mpr hp : (n : k) ≠ 0) hd

def rotate (c ζ : k) : T[X] →+* T[X] :=
  compRingHom (C (algebraMap k T c) + C (algebraMap k T ζ) * (X-C (algebraMap k T c)))

variable {c ζ : k} {I : Ideal T[X]}

theorem rotate_C (c ζ : k) (t : T) : rotate c ζ (C t) = C t := C_comp

theorem rotate_linear (c ζ : k) :
    rotate c ζ (X-C (algebraMap k T c)) =
      C (algebraMap k T ζ)*(X-C (algebraMap k T c)) := by
  rw [map_sub, rotate_C]
  change X.comp _ - _ = _
  rw [X_comp, add_sub_cancel_left]

theorem rotate_power (c : k) {n : ℕ} (hζ : ζ^n = 1) (a b : T) :
    rotate c ζ (form a b ((X-C (algebraMap k T c))^n)) =
      form a b ((X-C (algebraMap k T c))^n) := by
  rw [form, map_add, map_mul, rotate_C, rotate_C, map_pow, rotate_linear, mul_pow, ← map_pow,
    ← map_pow, hζ, map_one, map_one, one_mul]

theorem eval_rotate (c ζ : k) (F : T[X]) :
    eval (algebraMap k T c) (rotate c ζ F) = eval (algebraMap k T c) F := by
  change eval _ (F.comp _) = _
  rw [eval_comp, eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_C, sub_self,
    mul_zero, add_zero]

theorem rotate_difference (h : X - C (algebraMap k T c) ∈ I) (ζ : k) (F : T[X]) :
    rotate c ζ F - F ∈ I := by
  apply I.mem_of_dvd _ h
  rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_rotate, sub_self]

theorem rotate_ideal (h : X - C (algebraMap k T c) ∈ I) (hζ : ζ ≠ 0) :
    I.map (rotate c ζ) = I := by
  have stable (s : k) {F : T[X]} (hf : F ∈ I) : rotate c s F ∈ I := by
    have hu := I.add_mem (rotate_difference h s F) hf
    rwa [sub_add_cancel] at hu
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ hf => stable _ hf))
  intro F hF
  have he : rotate c ζ (rotate c ζ⁻¹ F) = F := by
    change (F.comp _).comp _ = F
    rw [comp_assoc, add_comp, C_comp, mul_comp, C_comp, sub_comp, X_comp, C_comp,
      add_sub_cancel_left, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hζ,
      map_one, map_one, one_mul, add_sub_cancel, comp_X]
  exact he ▸ Ideal.mem_map_of_mem (rotate c ζ) (stable ζ⁻¹ hF)

end KorasRussell.Cylinders.Separated
