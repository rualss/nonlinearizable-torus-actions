module

public import KorasRussell.Cylinders.Bases.NormalForm
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Polynomials independent of y

We use the concrete representatives in the four-variable polynomial ring.
Linearity in y gives injectivity on the subring of y-degree zero, and
primitivity is checked by differentiating a hypothetical factorization.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Bases

variable {k : Type*} [CommRing k]

/-- A representative in the polynomial algebra on x, z, t. -/
def NoY (f : Ambient k) : Prop := degreeOf 1 f = 0

namespace NoY

variable {f g : Ambient k}

theorem zero : NoY (0 : Ambient k) := degreeOf_zero _
theorem one : NoY (1 : Ambient k) := degreeOf_one _
theorem scalar (a : k) : NoY (C a : Ambient k) := degreeOf_C _ _
theorem x : NoY (X 0 : Ambient k) := degreeOf_X_of_ne (by decide)
theorem z : NoY (X 2 : Ambient k) := degreeOf_X_of_ne (by decide)
theorem t : NoY (X 3 : Ambient k) := degreeOf_X_of_ne (by decide)

theorem add (hf : NoY f) (hg : NoY g) : NoY (f+g) := by
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_add_le 1 f g).trans
  rw [show degreeOf 1 f = 0 from hf, show degreeOf 1 g = 0 from hg]
  exact le_rfl

theorem sub (hf : NoY f) (hg : NoY g) : NoY (f-g) := by
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_sub_le 1 f g).trans
  rw [show degreeOf 1 f = 0 from hf, show degreeOf 1 g = 0 from hg]
  exact le_rfl

theorem mul (hf : NoY f) (hg : NoY g) : NoY (f*g) := by
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_mul_le 1 f g).trans
  rw [show degreeOf 1 f = 0 from hf, show degreeOf 1 g = 0 from hg]

theorem pow (hf : NoY f) (n : ℕ) : NoY (f^n) := by
  apply Nat.eq_zero_of_le_zero
  apply (degreeOf_pow_le _ _ _).trans
  rw [show degreeOf 1 f = 0 from hf, mul_zero]

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Ambient k} (h : ∀ i ∈ s, NoY (f i)) :
    NoY (∑ i ∈ s, f i) :=
  Finset.sum_induction f NoY (fun _ _ => NoY.add) NoY.zero h

theorem exponent (hf : NoY f) {i : Exponent} (hi : i ∈ f.support) : i 1 = 0 :=
  Nat.eq_zero_of_le_zero ((monomial_le_degreeOf _ hi).trans_eq hf)

theorem derivative (hf : NoY f) : pderiv 1 f = 0 :=
  pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; exact not_not.mpr hf)

end NoY

section Domain

variable [IsDomain k] {F f : Ambient k}

/-- A polynomial of strictly smaller degree in one variable can be a multiple
of the given relation only if it vanishes. -/
theorem zero_of_dvd_of_degree_lt {i : Fin 4} (h : F ∣ f)
    (hlt : degreeOf i f < degreeOf i F) : f = 0 := by
  obtain ⟨g, rfl⟩ := h
  by_contra hn
  obtain ⟨hF, hg⟩ := mul_ne_zero_iff.mp hn
  rw [degreeOf_mul_eq hF hg] at hlt
  exact (Nat.not_lt_of_ge (Nat.le_add_right _ _)) hlt

theorem y_linear_degree (d : ℕ) (hf : NoY f) :
    degreeOf 1 (X 0^d * X 1 + f) = 1 := by
  have h : degreeOf 1 (X 0^d * X 1 : Ambient k) = 1 := by
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) (X_ne_zero _),
      degreeOf_X_pow_of_ne _ (by decide), degreeOf_X_self]
  rw [degreeOf_add_eq_of_degreeOf_lt (by rw [h, show degreeOf 1 f = 0 from hf]; decide), h]

omit [IsDomain k] in
theorem y_linear_derivative (d : ℕ) (hf : NoY f) :
    pderiv 1 (X 0^d * X 1 + f) = X 0^d := by
  rw [map_add, hf.derivative, Derivation.leibniz, (NoY.x.pow d).derivative,
    pderiv_X, Pi.single_eq_same]
  simp

end Domain

theorem prime_y_linear {k : Type*} [Field k] (d : ℕ) {f : Ambient k}
    (hf : NoY f) (hx : ¬ X 0 ∣ X 0^d * X 1 + f) : Prime (X 0^d * X 1 + f) := by
  let F := X 0 ^ d * X 1 + f
  have hdeg : degreeOf 1 F = 1 := y_linear_degree d hf
  have hF : F ≠ 0 := ne_zero_of_degreeOf_ne_zero (hdeg ▸ one_ne_zero)
  have hc : IsRelPrime (X 0 ^ d) F :=
    (prime_X.irreducible.isRelPrime_iff_not_dvd.mpr hx).pow_left
  have hu {a b : Ambient k} (h : F = a*b) (ha : NoY a) : IsUnit a := by
    apply hc _ (show a ∣ F from ⟨b, h⟩)
    have hder : pderiv 1 F = X 0^d := y_linear_derivative d hf
    rw [← hder, h, Derivation.leibniz, ha.derivative, smul_zero, add_zero, smul_eq_mul]
    exact dvd_mul_right _ _
  apply Irreducible.prime
  refine ⟨fun h => one_ne_zero (zero_of_dvd_of_degree_lt (F := F)
    (f := 1) h.dvd (by rw [degreeOf_one, hdeg]; decide)), ?_⟩
  intro a b hab
  change F = a * b at hab
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (hab ▸ hF : a*b ≠ 0)
  rw [hab, degreeOf_mul_eq ha hb] at hdeg
  by_cases h : degreeOf 1 a = 0
  · exact Or.inl (hu hab h)
  · exact Or.inr (hu (hab.trans (mul_comm _ _)) (show degreeOf 1 b = 0 by omega))

end KorasRussell.Bases
