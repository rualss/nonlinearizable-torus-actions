module

public import KorasRussell.CyclicCovers.Projection
public import KorasRussell.CyclicCovers.ResidueLift

/-! # The degree bound at a nonvertical locus -/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {T L : Type*} [CommRing T] [Field L]

/-- Passing to the coordinate field of the locus and evaluating the
polynomial line at its marked point recovers the original map. -/
theorem eval_line (ρ : T[X] →+* L) (a : T[X]) :
    eval (ρ X) (a.map (ρ.comp C)) = ρ a := by
  rw [eval_map, ← hom_eval₂, eval₂_C_X]

theorem line_divisibility (ρ : T[X] →+* L) (a : T[X]) {i : ℕ}
    (ha : ρ a = 0) (hi : i = 1 ∨ (i = 2 ∧ ρ (derivative a) = 0)) :
    (X - C (ρ X)) ^ i ∣ a.map (ρ.comp C) := by
  have he := (eval_line ρ a).trans ha
  rcases hi with rfl | ⟨rfl, hd⟩
  · rw [pow_one]
    exact dvd_iff_isRoot.mpr he
  · apply square_dvd_of_contact _ _ he
    rwa [derivative_map, eval_line]

variable {K : Type*} [Field K] [CharZero K] [Algebra K T] [IsDomain T]
    [UniqueFactorizationMonoid T[X]]

/-- For distinct contact orders, the smaller order is a strict lower
bound on the degree of the marked function in a nonvertical decomposition. -/
theorem projected_degree_gt {p q d i j : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hpq : i * p < j * q) (g y z t : T[X])
    [UniqueFactorizationMonoid (Pullback (-(X ^ p : K[X])) g)]
    (he : g + g ^ d * y + z ^ p + t ^ q = 0) (hg : Prime g) (hn : 0 < g.natDegree)
    (I : Ideal T[X]) [I.IsPrime] (hb : I.height ≤ 2)
    (hgI : g ∈ I) (hzI : z ∈ I) (htI : t ∈ I)
    (hi : i = 1 ∨ (i = 2 ∧ derivative z ∈ I))
    (hj : j = 1 ∨ (j = 2 ∧ derivative t ∈ I))
    (hne : (I.comap C).map C ≠ I) : i * p < g.natDegree := by
  let L := FractionRing (T[X] ⧸ I)
  let ρ := (algebraMap (T[X] ⧸ I) L).comp (Ideal.Quotient.mk I)
  let φ := ρ.comp C
  have hρ : RingHom.ker ρ = I :=
    (RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ L)).trans Ideal.mk_ker
  have hφ : RingHom.ker φ = I.comap C :=
    (RingHom.comap_ker ρ C).symm.trans (congrArg (Ideal.comap C) hρ)
  have hzer : ∀ a : T[X], ρ a = 0 ↔ a ∈ I := fun a ↦ by rw [← RingHom.mem_ker, hρ]
  have hc : CharZero L :=
    (RingHom.charZero_iff (ρ.comp (algebraMap K T[X])).injective).mp inferInstance
  have hi' : 0 < i := by omega
  have hJ := projection_principal I hb hne
  have hker : (RingHom.ker φ).IsPrincipal := hφ.symm ▸ hJ
  have hng : g.map φ ≠ 0 := by
    intro hz
    apply not_mem_principal_extension (I.comap C) hJ hg hn
    rw [← hφ, ← Polynomial.ker_mapRingHom, RingHom.mem_ker]
    exact hz
  have hi'' := line_divisibility ρ z ((hzer _).mpr hzI) (i := i) (by rwa [hzer])
  have hj'' := line_divisibility ρ t ((hzer _).mpr htI) (i := j) (by rwa [hzer])
  refine lt_of_lt_of_le (degree_gt_contact (K := K) φ hker (ρ X) hp hq hd hi' hpq
    g y z t he ?_ ?_ ?_ hi'' hj'' hng) natDegree_map_le
  · exact (eval_line ρ g).trans ((hzer _).mpr hgI)
  · exact (eval_line ρ z).trans ((hzer _).mpr hzI)
  · exact (eval_line ρ t).trans ((hzer _).mpr htI)

/-- A vertical ideal gives the polynomial coordinate algebra of the product. -/
def verticalEquiv (I : Ideal T[X]) (h : (I.comap C).map C = I) :
    (T[X] ⧸ I) ≃+* (T ⧸ I.comap C)[X] :=
  (Ideal.quotEquivOfEq h.symm).trans
    (Ideal.polynomialQuotientEquivQuotientPolynomial (I.comap C)).symm

end KorasRussell.PolynomialCover
