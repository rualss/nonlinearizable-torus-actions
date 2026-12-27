module

public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.Polynomial.Quotient

/-! # The projection of a nonvertical singular locus -/

@[expose] public section

open Polynomial

namespace KorasRussell.PolynomialCover

/-- At the distinguished locus the factor of `x` in the defining relation
is invertible. This makes the locus minimal over the two remaining
generators and gives the height bound. -/
theorem locus_height_le_two {R : Type*} [CommRing R] [IsNoetherianRing R]
    (x y z t : R) {p q d : ℕ} (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d)
    (he : x + x ^ d * y + z ^ p + t ^ q = 0)
    (I : Ideal R) [I.IsPrime] (hI : I = Ideal.span {x,z,t}) :
    I.height ≤ 2 := by
  have hx : x ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hz : z ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have ht : t ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hmin : I ∈ (Ideal.span {z,t}).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr ?_⟩, ?_⟩
    · intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
      rcases ha with rfl | rfl
      · exact hz
      · exact ht
    intro J hJ hle
    have hz' : z ∈ J := hJ.2 (Ideal.subset_span (by simp))
    have ht' : t ∈ J := hJ.2 (Ideal.subset_span (by simp))
    have hprod : x * (1 + x ^ (d - 1) * y) ∈ J := by
      rw [mul_add, mul_one, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ d)]
      rw [add_assoc (x + x ^ d * y), add_eq_zero_iff_eq_neg] at he
      rw [he]
      exact J.neg_mem (J.add_mem (J.pow_mem_of_mem hz' _ hp) (J.pow_mem_of_mem ht' _ hq))
    have hx' : x ∈ J := (hJ.1.mem_or_mem hprod).resolve_right (by
      intro h
      have hxy := I.mul_mem_right y (I.pow_mem_of_mem hx (d - 1) (by omega))
      exact I.one_notMem ((I.add_mem_iff_left hxy).mp (hle h)))
    rw [hI, Ideal.span_le]
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact hx'
    · exact hz'
    · exact ht'
  have hb := Ideal.height_le_ncard_of_mem_minimalPrimes_span
    ((Set.finite_singleton t).insert z) hmin
  by_cases h : z = t
  · simp [h] at hb
    exact hb.trans (by decide)
  · simpa [Set.ncard_pair h] using hb

variable {T : Type*} [CommRing T]

/-- If the extension of a coefficient ideal is principal, its generator
can be evaluated at zero to obtain a generator downstairs. -/
theorem principal_of_map_C (J : Ideal T)
    (h : (J.map (C : T →+* T[X])).IsPrincipal) : J.IsPrincipal := by
  obtain ⟨a, ha⟩ := h
  change J.map C = Ideal.span {a} at ha
  refine ⟨⟨eval 0 a, ?_⟩⟩
  apply le_antisymm
  · intro r hr
    have hr' := Ideal.mem_map_of_mem (C : T →+* T[X]) hr
    rw [ha, Ideal.mem_span_singleton] at hr'
    exact Ideal.mem_span_singleton.mpr (by simpa using map_dvd (evalRingHom 0) hr')
  · apply Ideal.span_le.mpr
    rw [Set.singleton_subset_iff, ← coeff_zero_eq_eval_zero]
    exact (Ideal.mem_map_C_iff.mp (by rw [ha]; exact Ideal.subset_span (by simp) :
      a ∈ J.map C)) 0

/-- A nonconstant prime polynomial cannot be divisible by a nonunit
coefficient. -/
theorem not_mem_principal_extension [IsDomain T] (J : Ideal T) [J.IsPrime]
    (h : J.IsPrincipal) {g : T[X]} (hg : Prime g) (hn : 0 < g.natDegree) :
    g ∉ J.map C := by
  obtain ⟨a, ha⟩ := h
  change J = Ideal.span {a} at ha
  intro hmem
  rw [ha, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hmem
  obtain ⟨b, hb⟩ := hmem
  rcases hg.irreducible.isUnit_or_isUnit hb with hu | hu
  · have hua : IsUnit a := by simpa using hu.map (evalRingHom 0)
    exact (Ideal.IsPrime.ne_top (inferInstance : J.IsPrime))
      (ha.trans (Ideal.span_singleton_eq_top.mpr hua))
  · rw [hb] at hn
    have hd := natDegree_mul_le (p := C a) (q := b)
    rw [natDegree_C, natDegree_eq_zero_of_isUnit hu] at hd
    omega

/-- A nonvertical prime of height at most two contracts to a principal
ideal. No finite-generation assumption on the coefficient algebra is needed. -/
theorem projection_principal [IsDomain T] [UniqueFactorizationMonoid T[X]]
    (I : Ideal T[X]) [I.IsPrime] (hb : I.height ≤ 2)
    (hne : (I.comap C).map C ≠ I) : (I.comap C).IsPrincipal := by
  apply principal_of_map_C
  let J := (I.comap C).map C
  have hlt : J < I := lt_of_le_of_ne Ideal.map_comap_le hne
  have hp := (Ideal.height_add_one_le_of_lt_of_isPrime hlt).trans hb
  have hh : J.height ≤ 1 := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    (by simpa only [one_add_one_eq_two] using hp)
  by_cases hz : J = ⊥
  · change J.IsPrincipal
    rw [hz]
    infer_instance
  · have hpos : 1 ≤ J.height :=
      Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hz)
    exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one (le_antisymm hh hpos)

end KorasRussell.PolynomialCover
