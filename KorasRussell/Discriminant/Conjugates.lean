module

public import KorasRussell.Discriminant.PrimitiveNorm

/-!
# The two factors of the primitive discriminant

Write `A = D A₀` and `c = D c₀`, with `A₀` and `c₀` relatively prime.
In the quadratic algebra with `u² = A² w² + c w + b`, the norm of
`2 A A₀ w + c₀ + 2 A₀ u` is exactly `c₀² − 4 A₀² b`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.Discriminant

variable {T : Type*} [CommRing T] {P : T[X]}

/-- The linear solution of the constant norm equation. -/
def linearFactor (P : T[X]) (A A₀ c₀ : T) : Double P :=
  ⟨C (2 * A * A₀) * X + C c₀, C (2 * A₀)⟩

theorem norm_linearFactor (A c b D A₀ c₀ : T)
    (hP : P = C (A ^ 2) * X ^ 2 + C c * X + C b)
    (hA : A = D * A₀) (hc : c = D * c₀) :
    (linearFactor P A A₀ c₀).norm = C (c₀ ^ 2 - 4 * A₀ ^ 2 * b) := by
  rw [norm_formula, hP, hA, hc]
  simp only [linearFactor, map_sub, map_pow, map_mul, map_ofNat]
  ring

/-- A common divisor of an element and its conjugate has norm dividing
both the square of the real part and the remaining term of the norm. -/
theorem conjugates_relPrime [DecompositionMonoid T[X]]
    (htwo : IsUnit (2 : T[X])) (V : Double P)
    (h : IsRelPrime V.re (P * V.im ^ 2)) : IsRelPrime V (star V) := by
  intro U hu hu'
  have he : V + star V = algebraMap T[X] (Double P) (2 * V.re) := by
    apply QuadraticAlgebra.ext <;> simp [two_mul]
  have hd := dvd_add hu hu'
  rw [he, map_mul, (htwo.map (algebraMap T[X] (Double P))).dvd_mul_left] at hd
  have hn := _root_.map_dvd QuadraticAlgebra.norm hd
  rw [QuadraticAlgebra.norm_algebraMap] at hn
  have hsub := dvd_sub hn (_root_.map_dvd QuadraticAlgebra.norm hu)
  rw [norm_formula V, sub_sub_cancel] at hsub
  exact QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (h.pow_left hn hsub)

variable [IsDomain T]

theorem primitive_linear (a b c : T) (hb : b ≠ 0) (hc : IsRelPrime b c) :
    IsRelPrime (C a * X + C c) (C b) := by
  intro g hg hg'
  have hdeg := natDegree_le_of_dvd hg' (C_ne_zero.mpr hb)
  rw [natDegree_C] at hdeg
  obtain ⟨u, rfl⟩ : ∃ u, g = C u := ⟨_, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)⟩
  have hub : u ∣ b := by simpa using _root_.map_dvd (evalRingHom 0) hg'
  have huc : u ∣ c := by simpa using _root_.map_dvd (evalRingHom 0) hg
  exact (hc hub huc).map C

theorem linearFactor_re_degree (A A₀ c₀ : T) (htwo : IsUnit (2 : T))
    (ha : A ≠ 0) (ha₀ : A₀ ≠ 0) : (linearFactor P A A₀ c₀).re.natDegree = 1 :=
  natDegree_linear (mul_ne_zero (mul_ne_zero htwo.ne_zero ha) ha₀)

theorem linearFactor_relPrime [DecompositionMonoid T[X]] (A A₀ c₀ : T) (htwo : IsUnit (2 : T))
    (ha : A ≠ 0) (ha₀ : A₀ ≠ 0) (hcop : IsRelPrime A₀ c₀)
    (hprime : Prime P) (hdeg : P.natDegree = 2) :
    IsRelPrime (linearFactor P A A₀ c₀) (star (linearFactor P A A₀ c₀)) := by
  let V := linearFactor P A A₀ c₀
  have htwop : IsUnit (2 : T[X]) := by simpa only [map_ofNat] using htwo.map C
  have hdeg' : V.re.natDegree = 1 := linearFactor_re_degree A A₀ c₀ htwo ha ha₀
  have hn : V.re ≠ 0 := ne_zero_of_natDegree_gt (by rw [hdeg']; decide : 0 < V.re.natDegree)
  have hp : IsRelPrime V.re P :=
    (hprime.irreducible.isRelPrime_iff_not_dvd.mpr (fun h ↦ by
      have := natDegree_le_of_dvd h hn
      omega)).symm
  have hu : IsRelPrime (2 * A₀) c₀ :=
    fun _ h h' ↦ hcop (htwo.dvd_mul_left.mp h) h'
  have hi : IsRelPrime V.re V.im :=
    primitive_linear _ _ _ (mul_ne_zero htwo.ne_zero ha₀) hu
  exact conjugates_relPrime htwop V (hp.mul_right hi.pow_right)

end KorasRussell.Discriminant
