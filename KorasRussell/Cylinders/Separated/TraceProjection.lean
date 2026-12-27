module

public import KorasRussell.Cylinders.Separated.Pair
public import KorasRussell.Cylinders.Separated.TracePower

/-!
# Detecting functions that descend through a polynomial argument

If the two substitutions agree on a positive power, their trace is a
scalar multiple of the original function. A suitable quotient in which
the function is independent of the free variable proves that the scalar
is nonzero.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

universe u

variable {k T N : Type u} [Field k] [CommRing T] [CommRing N]
variable [Algebra k T] [Algebra k N]
variable {P F x : T[X]} {ρ : T[X] →ₐ[k] N}

omit [Algebra k N] [Algebra k T] in
theorem map_constant (φ : T[X] →+* N)
    (h : ∀ i : ℕ, 0 < i → φ (C (F.coeff i)) = 0) :
    F.map (φ.comp C) = C (φ F) := by
  have he : F.map (φ.comp C) = C (φ (C (F.coeff 0))) := by
    ext i
    rw [coeff_map, coeff_C]
    split_ifs with hi
    · subst i; rfl
    · exact h i (Nat.pos_of_ne_zero hi)
  have hc := eval_coeff φ F
  rw [he, eval_C] at hc
  exact he.trans (congrArg C hc)

omit [Algebra k N] [Algebra k T] in
theorem trace_constant [Nontrivial T] [Nontrivial N] (hm : P.Monic) (hp : 0 < P.natDegree)
    (φ : T[X] →+* N) (h : ∀ i : ℕ, 0 < i → φ (C (F.coeff i)) = 0) :
    φ (traceP P F) = P.natDegree * φ F := by
  rw [map_traceP hm hp, map_constant φ h, traceRes_C (relation_monic hm hp _ _),
    relation_degree hm]

theorem trace_nonzero [Nontrivial T] [CharZero k] (hm : P.Monic) (hp : 0 < P.natDegree)
    (hρ : ∀ G, ρ G = 0 ↔ x ∣ G) {I : Ideal T[X]} (hx : x ∈ I) (hf : F ∉ I)
    (h : ∀ i : ℕ, 0 < i → C (F.coeff i) ∈ I) : ρ (traceP P F) ≠ 0 := by
  intro he
  let π := Ideal.Quotient.mk I
  have hz : π F ≠ 0 := Ideal.Quotient.eq_zero_iff_mem.not.mpr hf
  have : Nontrivial (T[X] ⧸ I) := ⟨_, _, hz⟩
  have hπ : π (traceP P F) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (I.mem_of_dvd ((hρ _).mp he) hx)
  rw [trace_constant hm hp π (fun i hi => Ideal.Quotient.eq_zero_iff_mem.mpr (h i hi))] at hπ
  have hu : IsUnit (P.natDegree : T[X] ⧸ I) := by
    have hu := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne' : (P.natDegree : k) ≠ 0)
    simpa only [map_natCast] using hu.map (algebraMap k (T[X] ⧸ I))
  exact hz (hu.mul_left_cancel (hπ.trans (mul_zero _).symm))

theorem fixed_power_of_unit [Nontrivial T] [IsDomain N]
    (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : InParameter P x) (hρ : ∀ G, ρ G = 0 ↔ x ∣ G)
    (hs : ∀ v : N, IsUnit v → ∃ c : k, algebraMap k N c = v)
    {u : PairRing ρ.toRingHom P} (hu : IsUnit u)
    (he : right ρ.toRingHom P F = left ρ.toRingHom P F * u) :
    right ρ.toRingHom P F ^ P.natDegree = left ρ.toRingHom P F ^ P.natDegree := by
  let Q := relation P (ρ.toRingHom.comp C) (ρ P)
  have hQ : Q.Monic := relation_monic hm hp _ _
  rw [right_apply, left_apply] at he
  obtain ⟨v,hv,hn⟩ := res_factor hQ hu he
  obtain ⟨c,rfl⟩ := hs v hv
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hv
    exact hv.ne_zero rfl
  have H : ρ.toRingHom (normP P F) = ρ.toRingHom (F^P.natDegree * C (algebraMap k T c)) := by
    rw [map_normP hm hp, map_mul, map_pow, ← Polynomial.algebraMap_apply]
    have hdeg : Q.natDegree = P.natDegree := relation_degree hm _ _
    rw [hdeg] at hn
    rw [show ρ.toRingHom (algebraMap k T[X] c) = algebraMap k N c from ρ.commutes c]
    exact hn
  have h := right_of_equal (ρ := ρ.toRingHom) hx hρ H
  rw [fixed_parameter _ (normP_inParameter hm hp F), map_mul, map_pow, right_C] at h
  have h₁ := congrArg (AdjoinRoot.of Q) H
  change left ρ.toRingHom P _ = left ρ.toRingHom P _ at h₁
  rw [map_mul, map_pow] at h₁
  have hv := (((isUnit_iff_ne_zero.mpr hc).map (algebraMap k T)).map C).map
    (left ρ.toRingHom P)
  exact hv.mul_right_cancel (h.symm.trans h₁)

theorem power_to_parameter [Nontrivial T] [IsDomain N] [CharZero k] [IsAlgClosed k]
    (hm : P.Monic) (hp : 0 < P.natDegree) (hρ : ∀ G, ρ G = 0 ↔ x ∣ G)
    {I : Ideal T[X]} (hx : x ∈ I) (hf : F ∉ I)
    (h : ∀ i : ℕ, 0 < i → C (F.coeff i) ∈ I)
    {m : ℕ} (hm' : 0 < m)
    (he : right ρ.toRingHom P F ^ m = left ρ.toRingHom P F ^ m) :
    ∃ G : T[X], InParameter P G ∧ ρ G = ρ F := by
  let Q := relation P (ρ.toRingHom.comp C) (ρ P)
  have hd : Q ∣ (F.map (ρ.toRingHom.comp C))^m - C (ρ F ^ m) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_C, map_pow, sub_eq_zero]
    exact he
  obtain ⟨c, hc⟩ := trace_power k (show Q.Monic from relation_monic hm hp _ _) hm' hd
  have hh : ρ (traceP P F) = algebraMap k N c * ρ F :=
    (map_traceP hm hp ρ.toRingHom F).trans hc
  have hn : c ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul] at hh
    exact trace_nonzero hm hp hρ hx hf h hh
  refine ⟨C (algebraMap k T c⁻¹) * traceP P F, ?_, ?_⟩
  · obtain ⟨U,hU⟩ := traceP_inParameter hm hp F
    exact ⟨C (algebraMap k T c⁻¹) * U, by rw [mul_comp, C_comp, hU]⟩
  · rw [map_mul, ← Polynomial.algebraMap_apply, ρ.commutes, hh, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ hn, map_one, one_mul]

end KorasRussell.Cylinders.Separated
