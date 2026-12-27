module

public import KorasRussell.Discriminant.Pell
public import KorasRussell.Discriminant.Pencil
public import KorasRussell.Discriminant.Uniqueness

/-!
# Splitting and norm equations for the double cover

For a fixed scalar translate, an arbitrary polynomial presentation of a
stabilized Koras–Russell ring admits at most one split prime divisor.
The splitting criterion uses the fraction field of the divisor itself.
-/

@[expose] public section

open Polynomial
open KorasRussell.PolynomialCover

namespace KorasRussell.Discriminant

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]

/-- The nontrivial Pell equation detects precisely the existence of a
split prime divisor. A split divisor imposes the degree and leading
coefficient restrictions and is unique up to associates. -/
theorem double_splitting (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X])
    (he : e (marked K p q d k) = g) (hn : 0 < g.natDegree) (α : K) :
    let P := g - algebraMap K T[X] α
    (∀ f : T, Prime f → (SquareMod P f ↔ NormSolution K P f)) ∧
    (∀ f : T, Prime f → SquareMod P f → Even g.natDegree ∧ IsSquare g.leadingCoeff) ∧
    (∀ f r : T, Prime f → Prime r → SquareMod P f → SquareMod P r → Associated f r) ∧
    (Pell P ↔ ∃ f : T, Prime f ∧ SquareMod P f) := by
  intro P
  obtain ⟨hdom, hfac, _, hunit⟩ := coefficient_properties p q d k hp hc hd e
  have : CharZero T := (RingHom.charZero_iff (algebraMap K T).injective).mp inferInstance
  obtain ⟨hdom', hfac', hunit'⟩ := double_cover p q d k hp hc hd e he α
  have hu : ∀ a : Double P, IsUnit a → a.im = 0 := by
    intro a ha
    obtain ⟨c, _, rfl⟩ := hunit' _ ha
    rfl
  have hdeg : P.natDegree = g.natDegree := by
    unfold P
    rw [Polynomial.algebraMap_apply, natDegree_sub_C]
  have hlead : P.leadingCoeff = g.leadingCoeff := by
    unfold P
    rw [Polynomial.algebraMap_apply]
    exact leadingCoeff_sub_of_degree_lt (degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hn))
  have hpos : 0 < P.natDegree := hdeg.symm ▸ hn
  refine ⟨fun _ hf ↦ squareMod_iff_normSolution hf hunit, fun _ hf hs ↦ ?_,
    fun _ _ hf hr hs hs' ↦ squareMod_unique hpos hu hf hr hs hs', pell_iff_split hpos hu⟩
  rw [← hdeg, ← hlead]
  exact degree_of_squareMod hpos hf hs

/-- In a quadratic expression with square leading coefficient, the
primitive discriminant generates the unique split divisor. -/
theorem quadratic_splitting (p q d k : ℕ) (hp : 0 < p) (hc : Nat.Coprime p q)
    (hd : 0 < d) (e : Base K p q d k ≃ₐ[K] T[X]) (A c b D A₀ c₀ : T)
    (ha : A ≠ 0) (he : e (marked K p q d k) = C (A ^ 2) * X ^ 2 + C c * X + C b)
    (hA : A = D * A₀) (hc' : c = D * c₀) (hcop : IsRelPrime A₀ c₀) (α : K)
    (f : T) (hf : Prime f) :
    SquareMod (e (marked K p q d k) - algebraMap K T[X] α) f ↔
      Associated f (c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α)) := by
  have := (coefficient_properties p q d k hp hc hd e).1
  let g := e (marked K p q d k)
  let P := g - algebraMap K T[X] α
  let H := c₀ ^ 2 - 4 * A₀ ^ 2 * (b - algebraMap K T α)
  let V := linearFactor P A A₀ c₀
  have hP : P = C (A ^ 2) * X ^ 2 + C c * X + C (b - algebraMap K T α) := by
    unfold P g
    rw [he, Polynomial.algebraMap_apply, map_sub, add_sub_assoc]
  have hH : Prime H := primitive_discriminant p q d k hp hc hd e A c b D A₀ c₀
    ha he hA hc' hcop α
  have hv : V.norm = C H := norm_linearFactor A c _ D A₀ c₀ hP hA hc'
  have hn : 0 < g.natDegree := by
    unfold g
    rw [he, natDegree_quadratic (pow_ne_zero _ ha)]
    decide
  have := (double_cover p q d k hp hc hd e rfl α).2.1
  have hs : SquareMod P H := (squareMod_iff_norm hH).mpr ⟨V, Associated.of_eq hv.symm⟩
  constructor
  · intro h
    exact (double_splitting p q d k hp hc hd e g rfl hn α).2.2.1 f H hf hH h hs
  · intro h
    exact (squareMod_iff_norm hf).mpr ⟨V, (h.map C).trans (Associated.of_eq hv.symm)⟩

end KorasRussell.Discriminant
