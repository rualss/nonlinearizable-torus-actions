module

public import KorasRussell.Cylinders.Bases.DerivationTransfer

/-!
# Leading derivations in one polynomial variable

An upper bound on the degree is kept throughout, even when the
coefficient at that bound vanishes.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Linear

variable {T : Type*} [CommRing T]

structure Top (n : ℕ) (f g : T[X]) : Prop where
  bound : f.natDegree ≤ n
  leading : g = C (f.coeff n) * X^n

namespace Top

variable {n m : ℕ} {f g h l : T[X]}

theorem zero : Top n (0 : T[X]) 0 :=
  ⟨by simp, by simp⟩

theorem monomial (c : T) (n : ℕ) : Top n (C c * X^n) (C c * X^n) :=
  ⟨natDegree_C_mul_X_pow_le c n, by rw [coeff_C_mul_X_pow, ite_eq_left rfl]⟩

theorem constant (c : T) : Top 0 (C c) (C c) := by simpa using monomial c 0

theorem variable_X : Top 1 (X : T[X]) X :=
  ⟨natDegree_X_le, by rw [coeff_X_one, map_one, pow_one, one_mul]⟩

theorem add (hf : Top n f g) (hh : Top n h l) : Top n (f+h) (g+l) :=
  ⟨(natDegree_add_le _ _).trans (max_le hf.bound hh.bound), by
    rw [hf.leading, hh.leading, coeff_add, map_add, add_mul]⟩

theorem mul (hf : Top n f g) (hh : Top m h l) : Top (n+m) (f*h) (g*l) :=
  ⟨natDegree_mul_le.trans (Nat.add_le_add hf.bound hh.bound), by
    rw [hf.leading, hh.leading, coeff_mul_add_eq_of_natDegree_le hf.bound hh.bound,
      map_mul, pow_add, mul_mul_mul_comm]⟩

theorem weaken (hf : Top n f g) (hlt : n < m) : Top m f 0 :=
  ⟨hf.bound.trans hlt.le, by rw [coeff_eq_zero_of_natDegree_lt (hf.bound.trans_lt hlt),
    map_zero, zero_mul]⟩

theorem sum {ι : Type*} {s : Finset ι} {f g : ι → T[X]} (h : ∀ i ∈ s, Top n (f i) (g i)) :
    Top n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (T := T) (n := n))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {k : Type*} [Field k] [Algebra k T]
variable {D E : Derivation k T[X] T[X]}

theorem deriv_monomial (hC : ∀ c, Top m (D (C c)) (E (C c)))
    (hX : Top (1+m) (D X) (E X)) (c : T) (n : ℕ) :
    Top (n+m) (D (C c * X^n)) (E (C c * X^n)) := by
  induction n with
  | zero => simpa using hC c
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, D.leibniz, E.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul]
    apply Top.add
    · rw [Nat.add_assoc]
      exact (monomial c n).mul hX
    · rw [Nat.add_comm n, Nat.add_assoc]
      exact variable_X.mul ih

theorem derivative (hf : Top n f g) (hC : ∀ c, Top m (D (C c)) (E (C c)))
    (hX : Top (1+m) (D X) (E X)) : Top (n+m) (D f) (E g) := by
  have hs : Top (n+m) (∑ i ∈ Finset.range (n+1), D (C (f.coeff i) * X ^ i))
      (∑ i ∈ Finset.range (n+1), if i = n then E (C (f.coeff i) * X ^ i) else 0) := by
    apply sum
    intro i hi
    have hu := deriv_monomial hC hX (f.coeff i) i
    split_ifs with he
    · subst i; exact hu
    · have hlt : i < n := by rw [Finset.mem_range] at hi; omega
      exact hu.weaken (by omega)
  rw [← map_sum, ← f.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hf.bound),
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self _)), ← hf.leading] at hs
  exact hs

theorem iterate (hf : Top n f g) (hC : ∀ c, Top m (D (C c)) (E (C c)))
    (hX : Top (1+m) (D X) (E X)) (j : ℕ) :
    Top (n+j*m) (D^[j] f) (E^[j] g) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Nat.succ_mul, ← Nat.add_assoc]
    exact ih.derivative hC hX

theorem killed (hf : Top n f g) (hC : ∀ c, Top m (D (C c)) (E (C c)))
    (hX : Top (1+m) (D X) (E X)) (hn : LND.LocallyNilpotent D) : Killed E g := by
  obtain ⟨j,hj⟩ := hn f
  refine ⟨j, ?_⟩
  rw [(hf.iterate hC hX j).leading, hj, coeff_zero, map_zero, zero_mul]

theorem nilpotent (hC : ∀ c, Top m (D (C c)) (E (C c)))
    (hX : Top (1+m) (D X) (E X)) (hn : LND.LocallyNilpotent D) :
    LND.LocallyNilpotent E := by
  intro p
  change Killed E p
  induction p using Polynomial.induction_on with
  | C c => exact (constant c).killed hC hX hn
  | add p q hp hq => exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ, ← mul_assoc]
    exact ih.mul (variable_X.killed hC hX hn)

end Top
end KorasRussell.Cylinders.Linear
