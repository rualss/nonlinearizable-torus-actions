module

public import KorasRussell.Cylinders.Slopes.InitialCoordinate

/-!
# A finite order estimate for slopes nonzero on the singular line

With the perturbed pole weight the three base letters have weight at
most minus one. For a polynomial in these letters, its difference
from the constant term has this same upper bound. Large powers of
the difference can lower any prescribed initial weight below zero.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Slopes

variable {k : Type*} [Field k] {p q d N M : ℕ}

def low : Weight := toLex (-1,0)

theorem low_neg : low < 0 := by
  apply Prod.Lex.lt_iff.mpr
  left
  exact neg_one_lt_zero

namespace Form

variable {a : source k p q d} {u : target k p q d} {r s : Weight}

theorem relax (h : Form N M r a u) (hle : r ≤ s) : ∃ v, Form N M s a v := by
  rcases hle.eq_or_lt with rfl|hlt
  · exact ⟨_,h⟩
  · exact ⟨_,h.weaken hlt⟩

theorem pow (h : Form N M r a u) (n : ℕ) : Form N M (n • r) (a^n) (u^n) := by
  induction n with
  | zero =>
    rw [zero_smul,pow_zero,pow_zero]
    simpa only [map_one] using (scalar (p := p) (q := q) (d := d) (N := N) (M := M) (1 : k))
  | succ n ih =>
    rw [succ_nsmul,pow_succ,pow_succ]
    exact ih.mul h

theorem lower (h : Form N M low a u) (b : source k p q d) :
    ∃ n : ℕ, Form N M 0 (b * a^n) 0 := by
  obtain ⟨r,v,hv⟩ := exists_form b N M
  let n := (ofLex r).1.toNat + 1
  refine ⟨n,(hv.mul (h.pow n)).weaken ?_⟩
  apply Prod.Lex.lt_iff.mpr
  left
  simp [low,n]
  omega

end Form

variable {a : KR k p q d}

theorem base_strict (hp : 2 ≤ p) (hq : 2 ≤ q) (hN : 0 < N)
    (ε : KR k p q d →ₐ[k] k) (hx : ε (KR.x k p q d) = 0)
    (hz : ε (KR.z k p q d) = 0) (ht : ε (KR.t k p q d) = 0)
    (ha : a ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d}) :
    ∃ v, Form N 1 low (C a - algebraMap k (source k p q d) (ε a)) v := by
  let c (a : KR k p q d) := algebraMap k (source k p q d) (ε a)
  have reduce (a : KR k p q d) (h : ∃ v, Form N 1 low (C a-c a) v) :
      ∃ v, Form N 1 0 (C a) v := by
    obtain ⟨v,hv⟩ := h
    have hu := (hv.weaken low_neg).add (Form.scalar (ε a))
    rw [show c a = algebraMap k _ (ε a) from rfl,sub_add_cancel] at hu
    exact ⟨_,hu⟩
  induction ha using Algebra.adjoin_induction with
  | mem t h =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · rw [hx,map_zero,sub_zero]
      exact (Form.generator 0).relax (by simp [pole,low,Prod.Lex.le_iff];omega)
    · rw [hz,map_zero,sub_zero]
      exact (Form.generator 2).relax (by simp [pole,low,Prod.Lex.le_iff];omega)
    · rw [ht,map_zero,sub_zero]
      exact (Form.generator 3).relax (by simp [pole,low,Prod.Lex.le_iff];omega)
  | algebraMap a =>
    rw [ε.commutes,Algebra.algebraMap_self_apply,Polynomial.algebraMap_apply,sub_self]
    exact ⟨_,Form.zero⟩
  | add a b _ _ h h' =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := h'
    rw [map_add,map_add,map_add,add_sub_add_comm]
    exact ⟨_,hu.add hv⟩
  | mul a b _ _ h h' =>
    obtain ⟨t,ht⟩ := reduce b h'
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := h'
    have h₀ := hu.mul ht
    have h₁ := (Form.scalar (ε a)).mul hv
    rw [add_zero] at h₀
    rw [zero_add] at h₁
    have hh := h₀.add h₁
    rw [map_mul,map_mul,map_mul]
    convert Exists.intro _ hh using 2
    ring

end KorasRussell.Cylinders.Slopes
