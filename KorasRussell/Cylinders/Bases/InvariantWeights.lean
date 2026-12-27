module

public import KorasRussell.Cylinders.Bases.DegreeSeparation

/-!
# Every invariant of a nonzero locally nilpotent derivation lies in the base

The highest nonzero derivatives of x and z would give two homogeneous
invariants. Separation of the trajectory degrees forces each invariant to
have the weight of a power of y. These two weights are incompatible.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.LND

namespace KorasRussell.Bases

variable {k : Type*} [Field k] [CharZero k] {p q d : ℕ}

section Cone

variable {D : Derivation k (Cone k p q d) (Cone k p q d)}
variable (hn : LocallyNilpotent D)

private theorem monomial_degree (hp : 2 ≤ p) (hq : 2 ≤ q) (hy : D (coord k p q d 1) = 0)
    (i : Exponent) {c : k} (hc : c ≠ 0) :
    coneProj k p q d (monomial i c) ≠ 0 ∧
    orbitDegree hn (coneProj k p q d (monomial i c)) =
      timeWeight (orbitDegree hn (coord k p q d 0)) (orbitDegree hn (coord k p q d 2))
        (orbitDegree hn (coord k p q d 3)) i := by
  have : IsDomain (Cone k p q d) := cone_domain (by omega)
  have he : coneProj k p q d (C c) = algebraMap k (Cone k p q d) c :=
    (coneProj k p q d).commutes c
  have hC : algebraMap k (Cone k p q d) c ≠ 0 :=
    (map_eq_zero_iff _ (algebraMap k _).injective).not.mpr hc
  have h (j : Fin 4) : coneProj k p q d (X j) ^ i j ≠ 0 :=
    pow_ne_zero _ (cone_generator_ne_zero hp _)
  have h₀ := mul_ne_zero (h 0) (h 1)
  have h₁ := mul_ne_zero h₀ (h 2)
  have h₂ := mul_ne_zero h₁ (h 3)
  simp only [monomial_four, map_mul, map_pow, he]
  refine ⟨mul_ne_zero hC h₂, ?_⟩
  rw [orbitDegree.mul hn hC h₂, orbitDegree.mul hn h₁ (h 3), orbitDegree.mul hn h₀ (h 2),
    orbitDegree.mul hn (h 0) (h 1), orbitDegree.pow, orbitDegree.pow, orbitDegree.pow,
    orbitDegree.pow, (orbitDegree.eq_zero hn).mpr (D.map_algebraMap c), zero_add,
    (orbitDegree.eq_zero hn).mpr (show D (coneProj k p q d (X 1)) = 0 from hy),
    Nat.mul_zero, add_zero]
  rfl

private theorem homogeneous_invariant (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hy : D (coord k p q d 1) = 0)
    (hdeg : DegreePattern p q d (orbitDegree hn (coord k p q d 0))
      (orbitDegree hn (coord k p q d 2)) (orbitDegree hn (coord k p q d 3)))
    {a : Cone k p q d} {r : Weight} (hw : HasWeight a r) (ha : a ≠ 0) (hi : D a = 0) :
    offset p q d r = 0 := by
  obtain ⟨f, hf, rfl⟩ := hw
  obtain ⟨g, hg, hg', he⟩ := cone_reduced (by omega) hf
  rw [← he] at hi ha
  let term (j : Exponent) := coneProj k p q d (monomial j (g.coeff j))
  have hterm (j : Exponent) (hj : j ∈ g.support) :=
    monomial_degree hn hp hq hy j (mem_support_iff.mp hj)
  have hnz (j : Exponent) (hj : j ∈ g.support) : term j ≠ 0 := (hterm j hj).1
  have hinj (i : Exponent) (hi : i ∈ g.support) (j : Exponent) (hj : j ∈ g.support)
      (hd : orbitDegree hn (term i) = orbitDegree hn (term j)) : i = j := by
    have hr := (degreeOf_lt_iff (show 0 < p by omega)).mp hg
    apply hdeg.separate hc (hr i hi) (hr j hj)
    · exact (hg' (mem_support_iff.mp hi)).trans (hg' (mem_support_iff.mp hj)).symm
    · exact (hterm i hi).2.symm.trans (hd.trans (hterm j hj).2)
  have hsum : D (∑ j ∈ g.support, term j) = 0 := by
    dsimp only [term]
    rwa [← map_sum, support_sum_monomial_coeff]
  have hg0 : g ≠ 0 := by intro h; rw [h, map_zero] at ha; contradiction
  obtain ⟨j, hj⟩ := support_nonempty.mpr hg0
  have hzero := orbitDegree.sum_invariant hn hnz hinj hsum j hj
  rw [← hg' (mem_support_iff.mp hj)]
  exact hdeg.offset_zero ((hterm j hj).2.symm.trans hzero)

include hn in
/-- A nonzero homogeneous locally nilpotent derivation on the initial
hypersurface cannot kill y. -/
theorem cannot_kill_y (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) {s : Weight} (hne : ∃ i : Fin 4, D (coord k p q d i) ≠ 0)
    (hw : ∀ i n, HasWeight (D^[n] (coord k p q d i)) (weights p q d i + n • s))
    (hy : D (coord k p q d 1) = 0) : False := by
  have hdeg := degree_pattern hp hq hd hn hne hw hy
  have h (i : Fin 4) :=
    orbitDegree.last hn (cone_generator_ne_zero (k := k) (q := q) (d := d) hp i)
  apply hdeg.incompatible (s := s)
  · exact homogeneous_invariant hn hp hq hc hy hdeg (hw 0 _) (h 0).1 (h 0).2
  · exact homogeneous_invariant hn hp hq hc hy hdeg (hw 2 _) (h 2).1 (h 2).2

end Cone

theorem invariant_inBase (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {D : Derivation k (KR k p q d) (KR k p q d)} (hn : LocallyNilpotent D)
    (hne : ∃ a, D a ≠ 0) {a : KR k p q d} (ha : D a = 0) : InBase a := by
  by_contra hb
  obtain ⟨E, _, hE, hne', hw, hy⟩ := kills_y_of_not_inBase (by omega) (by omega) D hn hne ha hb
  exact cannot_kill_y hE hp hq hc hd hne' hw hy

end KorasRussell.Bases
