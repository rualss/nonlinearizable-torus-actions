module

public import KorasRussell.Cylinders.Separated.Horizontal

/-!
# The scalar critical fibre has a unique root

A second root would force the slope to be a unit on the plane. Since
the plane has only scalar units, the deviation from a scalar slope
factors through its projected divisor. This gives a forbidden contact.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated.Presentation

universe u

variable {k T : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing T] [Algebra k T]
variable {p q d : ℕ} (M : Presentation k T p q d)
variable {a b f u : T} {c c' : k} {Q : k[X]}

omit [IsAlgClosed k] in
private theorem coprime (h : X - C (algebraMap k T c) ∈ M.locus)
    (hx : M.x = form a (f^2*u) (Q.map (algebraMap k T)))
    (he : Q.eval c' = 0) (hn : c' ≠ c) : IsCoprime a f := by
  let J := Ideal.span {a,f}
  have ht : J = ⊤ := by
    by_contra ht
    obtain ⟨K,hK,hl⟩ := Ideal.exists_le_maximal J ht
    let V := K.comap (evalRingHom (algebraMap k T c'))
    have ha : C a ∈ V := by
      change eval (algebraMap k T c') (C a) ∈ K
      rw [eval_C]
      exact hl (Ideal.subset_span (by simp))
    have hf : C f ∈ V := by
      change eval (algebraMap k T c') (C f) ∈ K
      rw [eval_C]
      exact hl (Ideal.subset_span (by simp))
    have hQ : Q.map (algebraMap k T) ∈ V := by
      change eval (algebraMap k T c') (Q.map (algebraMap k T)) ∈ K
      rw [eval_map_apply, he, map_zero]
      exact K.zero_mem
    have hu : M.x ∈ V^2 := by
      rw [hx, form, map_mul, map_pow]
      apply Ideal.add_mem _ _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hf 2))
      rw [pow_two]
      exact Ideal.mul_mem_mul ha hQ
    have hc := M.locus_minimal (show V.IsPrime from Ideal.IsPrime.comap _) hu h
    change eval (algebraMap k T c') (X - C (algebraMap k T c)) ∈ K at hc
    rw [eval_sub, eval_X, eval_C, ← map_sub] at hc
    exact hK.ne_top (K.eq_top_of_isUnit_mem hc
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map _))
  exact Ideal.mem_span_pair.mp (show (1 : T) ∈ J from ht.symm ▸ Submodule.mem_top)

omit [CharZero k] [IsAlgClosed k] in
private theorem scalar_slope (hf : M.locus.comap C = Ideal.span {f})
    (h : IsCoprime a f) : ∃ c : k, c ≠ 0 ∧ ∃ v, a = algebraMap k T c + f*v := by
  have hz : M.planeMap (C f) = 0 := by
    rw [M.plane_zero]
    change f ∈ M.locus.comap C
    rw [hf]
    exact Ideal.subset_span (by simp)
  have hu : IsUnit (M.planeMap (C a)) := by
    obtain ⟨r,s,he⟩ := h
    have hr := congrArg (fun t => M.planeMap (C t)) he
    simp only [map_add, map_mul, map_one, hz, mul_zero, add_zero] at hr
    exact IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans hr)
  obtain ⟨P,hP,hC⟩ := Polynomial.isUnit_iff.mp hu
  obtain ⟨c,hc,rfl⟩ := Polynomial.isUnit_iff.mp hP
  have hd : f ∣ a - algebraMap k T c := by
    rw [← Ideal.mem_span_singleton, ← hf]
    change C (a - algebraMap k T c) ∈ M.locus
    rw [← M.plane_zero, map_sub, map_sub, ← Polynomial.algebraMap_apply,
      M.planeMap.commutes, ← hC]
    exact sub_self _
  obtain ⟨v,hv⟩ := hd
  exact ⟨c,hc.ne_zero,v, by rw [← hv, add_sub_cancel]⟩

theorem unique_root [IsDomain T] (h : X - C (algebraMap k T c) ∈ M.locus)
    (hpr : (M.locus.comap C).IsPrincipal) (hx : M.x = form a b (Q.map (algebraMap k T)))
    (hQ : 2 ≤ Q.natDegree) (hd : derivative (Q.map (algebraMap k T)) ∈ M.locus)
    (hc : Q.eval c = 0) (he : Q.eval c' = 0) : c' = c := by
  by_contra hn
  obtain ⟨f,hf⟩ := hpr
  change M.locus.comap C = Ideal.span {f} at hf
  have hb := eval_square h M.x_square
  rw [hx, form, eval_add, eval_mul, eval_C, eval_C, eval_map_apply, hc, map_zero, mul_zero,
    zero_add, hf, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hb
  obtain ⟨u,rfl⟩ := hb
  obtain ⟨r,hr,v,hv⟩ := M.scalar_slope hf (M.coprime h hx he hn)
  have hQ' : 2 ≤ (C r * Q).natDegree := by rw [natDegree_C_mul hr]; exact hQ
  have hfd : C f ∈ M.locus := by
    change f ∈ M.locus.comap C
    rw [hf]
    exact Ideal.subset_span (by simp)
  have hQt : Q.map (algebraMap k T) ∈ M.locus := by
    apply M.locus.mem_of_dvd _ h
    rw [dvd_iff_isRoot, IsRoot.def, eval_map_apply, hc, map_zero]
  let G := C v * Q.map (algebraMap k T) + C f * C u
  apply M.contact _ hQ' X (C f) G _ hfd
    (M.locus.add_mem (M.locus.mul_mem_left _ hQt) (M.locus.mul_mem_right _ hfd))
  · rw [hx, form, hv, map_add, map_mul, map_mul, map_pow, _root_.map_mul, aeval_C,
      ← scalar_map, Polynomial.algebraMap_apply]
    dsimp only [G]
    ring
  · rw [derivative_C_mul, _root_.map_mul, ← scalar_map]
    rw [derivative_map] at hd
    exact M.locus.mul_mem_left _ hd

end KorasRussell.Cylinders.Separated.Presentation
