module

public import KorasRussell.Cylinders.Separated.Trace
public import KorasRussell.Cylinders.Linear.SurfaceDependence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Scalar multiples detected by the trace

When a positive power of a function has the same value at all roots,
each value is a scalar multiple of the designated one. The linear
coefficient of the norm is therefore a scalar multiple as well.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

universe u

variable {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] {m : ℕ}

theorem scalar_multiple (k : Type u) [Field k] [IsAlgClosed k] [Algebra k L]
    (hm : 0 < m) {a b : L} (h : a^m = b^m) : ∃ c : k, a = algebraMap k L c * b := by
  by_cases hb : b = 0
  · rw [hb, zero_pow hm.ne'] at h
    exact ⟨0, by rw [hb, mul_zero]; by_contra hn; exact pow_ne_zero m hn h⟩
  have ha : IsAlgebraic k (a/b) := by
    refine ⟨X^m - C 1, X_pow_sub_C_ne_zero hm _, ?_⟩
    rw [map_sub, map_pow, aeval_X, aeval_C, map_one, div_pow, h,
      div_self (pow_ne_zero _ hb), sub_self]
  obtain ⟨c, hc⟩ := Linear.scalar_of_algebraic ha
  exact ⟨c, (div_eq_iff hb).mp hc.symm⟩

omit [IsAlgClosed k] in
private theorem product_coeff (S : Multiset L) (G : L[X]) (a : L)
    (h : ∀ b ∈ S, ∃ c : k, eval b G = algebraMap k L c * a) :
    let U := (S.map fun b => 1 + X * C (eval b G)).prod
    U.coeff 0 = 1 ∧ ∃ c : k, U.coeff 1 = algebraMap k L c * a := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, 0, by simp [Polynomial.coeff_one]⟩
  | @cons b S ih =>
    obtain ⟨c,hc⟩ := h b (Multiset.mem_cons_self _ _)
    obtain ⟨h₀,d,hd⟩ := ih (fun r hr => h r (Multiset.mem_cons_of_mem hr))
    dsimp only
    rw [Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨he,hf⟩ := coeff_linear_product (eval b G)
      ((S.map fun r => 1 + X * C (eval r G)).prod)
    refine ⟨he.trans h₀, d+c, ?_⟩
    rw [hf, hd, h₀, hc, mul_one, map_add, add_mul]

private theorem trace_power_field (k : Type u) [Field k] [IsAlgClosed k] [Algebra k L]
    [IsAlgClosed L] {P G : L[X]} {a : L} (hP : P.Monic) (hm : 0 < m)
    (hd : P ∣ G^m - C (a^m)) :
    ∃ c : k, traceRes P G = algebraMap k L c * a := by
  have hs := IsAlgClosed.splits P
  have hr (b : L) (hb : b ∈ P.roots) : ∃ c : k, eval b G = algebraMap k L c * a := by
    obtain ⟨U,hu⟩ := hd
    apply scalar_multiple k hm
    have hz : eval b P = 0 := (mem_roots hP.ne_zero).mp hb
    have he := congrArg (eval b) hu
    rwa [eval_sub, eval_pow, eval_C, eval_mul, hz, zero_mul, sub_eq_zero] at he
  let H : Polynomial L[X] := 1 + C X * G.map C
  have he (b : L) : eval (C b) H = 1 + X * C (eval b G) := by
    rw [show H = _ from rfl, eval_add, eval_one, eval_mul, eval_C, eval_map_apply]
  have hnorm : res (P.map C) H = (P.roots.map fun b => 1 + X * C (eval b G)).prod := by
    rw [res, resultant_eq_prod_eval _ _ _ le_rfl (hs.map C), (hP.map C).leadingCoeff,
      one_pow, one_mul, hs.roots_map C, Multiset.map_map]
    simp only [Function.comp_def, he]
  unfold traceRes
  change ∃ c : k, (res (P.map C) H).coeff 1 = _
  rw [hnorm]
  exact (product_coeff _ _ _ hr).2

theorem trace_power {R : Type u} [CommRing R] [IsDomain R]
    (k : Type u) [Field k] [IsAlgClosed k] [Algebra k R]
    {P G : R[X]} {a : R} (hP : P.Monic) (hm : 0 < m)
    (hd : P ∣ G^m - C (a^m)) :
    ∃ c : k, traceRes P G = algebraMap k R c * a := by
  let K := AlgebraicClosure (FractionRing R)
  let ι := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have hi : Function.Injective ι :=
    (algebraMap (FractionRing R) K).injective.comp (IsFractionRing.injective _ _)
  let : Algebra k K := (ι.comp (algebraMap k R)).toAlgebra
  have hd' := _root_.map_dvd (mapRingHom ι) hd
  rw [map_sub, map_pow, coe_mapRingHom, map_C, map_pow] at hd'
  obtain ⟨c, hc⟩ := trace_power_field k (hP.map ι) hm hd'
  refine ⟨c, hi ?_⟩
  rw [map_traceRes hP, map_mul, hc]
  rfl

end KorasRussell.Cylinders.Separated
