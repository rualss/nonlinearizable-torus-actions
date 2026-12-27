module

public import ComplexityTwo.Gluing
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.LinearCombination

/-!
Inverse rational powers in the actual (x)-adic completion. Instead of the
binomial expansion, iterate the correction r ↦ r − (L r^n − 1)/n.
-/
@[expose] public section

namespace ComplexityTwo.Roots
open Finset
variable {A : Type*} [CommRing A] {x L ν : A} {n : ℕ}

def rootStep (L ν : A) (n : ℕ) : ℕ → A
  | 0 => 1
  | k+1 => let r := rootStep L ν n k; r - ν*(L*r^n-1)

theorem improve (hL : x ∣ L - 1) (hν : (n : A)*ν=1) {r : A} (hr : x ∣ r-1)
    {k : ℕ} (h : x^k ∣ L*r^n-1) :
    let s := r-ν*(L*r^n-1)
    x ∣ s-1 ∧ x^(k+1) ∣ L*s^n-1 := by
  intro s
  let π := Ideal.Quotient.mk (Ideal.span {x})
  have hL' : π L = 1 := by
    rw [← map_one π]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hL)
  have hr' : π r = 1 := by
    rw [← map_one π]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hr)
  have hs : π s = 1 := by
    dsimp only [s]
    rw [map_sub,map_mul,map_sub,map_mul,map_pow,map_one,hL',hr',one_pow,one_mul,
      sub_self,mul_zero,sub_zero]
  let T := ∑ i ∈ range n, s^i*r^(n-1-i)
  have ht : π T = n := by simp [T,hs,hr']
  have hu : x ∣ 1-L*ν*T := by
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    change π 1 = π (L*ν*T)
    rw [map_one,map_mul,map_mul,hL',one_mul,ht,mul_comm,← map_natCast π,← map_mul,hν,map_one]
  have hw : L*s^n-1 = (L*r^n-1)*(1-L*ν*T) := by
    have hg : T*(s-r) = s^n-r^n := geom_sum₂_mul s r n
    have hd : s-r = -ν*(L*r^n-1) := by dsimp only [s]; ring
    rw [hd] at hg
    linear_combination -L*hg
  refine ⟨?_, ?_⟩
  · exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hs.trans (map_one π).symm))
  · rw [hw,pow_succ]; exact mul_dvd_mul h hu

theorem rootStep_bound (hL : x ∣ L-1) (hν : (n : A)*ν=1) (k : ℕ) :
    x ∣ rootStep L ν n k - 1 ∧ x^k ∣ L*(rootStep L ν n k)^n-1 := by
  induction k with
  | zero => simp [rootStep]
  | succ k ih => exact improve hL hν ih.1 ih.2

theorem inverse_root (hL : x ∣ L-1) (hn : IsUnit (n : A)) :
    let i := algebraMap A (Gluing.Hat x)
    ∃ r : Gluing.Hat x, i L * r^n = 1 ∧ i x ∣ r-1 := by
  intro i
  obtain ⟨ν,hν⟩ := isUnit_iff_exists_inv.mp hn
  let I := Ideal.span {x}
  let a := rootStep L ν n
  have ha (k : ℕ) : a k ≡ a (k+1) [SMOD I^k • (⊤ : Ideal A)] := by
    rw [SModEq.sub_mem]
    have he : a k - a (k+1) = ν*(L*(a k)^n-1) := by rw [show a (k+1) =
      a k - ν*(L*(a k)^n-1) from rfl, sub_sub_cancel]
    rw [he]
    simpa [I,Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
      (rootStep_bound hL hν k).2.mul_left ν
  let u := AdicCompletion.AdicCauchySequence.mk I A a ha
  let r := AdicCompletion.mk I A u
  have hu (k : ℕ) : AdicCompletion.evalₐ I k r = Ideal.Quotient.mk (I^k) (a k) :=
    AdicCompletion.evalₐ_mk I k u
  refine ⟨r,?_,?_⟩
  · apply AdicCompletion.ext_evalₐ
    intro k
    change AdicCompletion.evalₐ I k (AdicCompletion.of I A L * r^n) =
      AdicCompletion.evalₐ I k 1
    rw [map_mul,map_pow,AdicCompletion.evalₐ_of,hu,map_one,← map_pow,← map_mul,
      ← map_one (Ideal.Quotient.mk (I^k)), Ideal.Quotient.eq]
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    exact (rootStep_bound hL hν k).2
  · have hh : AdicCompletion.evalOneₐ I r = 1 := by
      rw [← AdicCompletion.factorₐ_evalₐ_one, hu]
      change Ideal.Quotient.mk I (a 1) = 1
      rw [← map_one (Ideal.Quotient.mk I)]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (rootStep_bound hL hν 1).1)
    have hmem : r-1 ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom :=
      RingHom.mem_ker.mpr (by simp [hh])
    rw [AdicCompletion.ker_evalOneₐ_eq_map I (Submodule.fg_span_singleton x),
      Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at hmem
    exact hmem

end ComplexityTwo.Roots
