module

public import KorasRussell.Gluing.Polynomial
public import KorasRussell.Stabilization.Elimination
public import KorasRussell.Cylinders.Bases.MakarLimanov

/-!
# The marked double cylinders

The exponent refers to the last variable of the hypersurface equation.
The functions named `xyz` are the three classes on which we prescribe the
reduction. An open step records cleared generation with that reduction.
A global step consists of an actual algebra equivalence.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

open MvPolynomial Gluing

abbrev Base (k : Type*) [CommRing k] (n : ℕ) := KR k 2 n 2
abbrev Double (k : Type*) [CommRing k] (n : ℕ) := Poly 2 (Base k n)
abbrev Plane (k : Type*) [CommRing k] := Poly 3 k
abbrev Total (k : Type*) [CommRing k] := Poly 2 (Plane k)

variable (k : Type*) [CommRing k] (n : ℕ)

/-- Three marked functions on the double cylinder. -/
def xyz : Fin 3 → Double k n :=
  ![C (KR.x k 2 n 2), C (KR.y k 2 n 2), C (KR.z k 2 n 2)]

/-- Distinguished coordinate on the base line. -/
def t : Double k n := C (KR.t k 2 n 2)

def axis : Plane k := axisPolynomial k 2 2

theorem rel :
    xyz k n 0 + xyz k n 0 ^ 2 * xyz k n 1 + xyz k n 2 ^ 2 + t k n ^ n = 0 := by
  have h := congrArg (C : Base k n →+* Double k n) (KR.rel k 2 n 2)
  rw [map_add, map_add, map_add, map_mul, map_pow, map_pow, map_pow, map_zero] at h
  exact h

theorem generated {S : Type*} [CommRing S] (g : Double k n →+* S) (U : Subring S)
    (hc : ∀ c : k, g (algebraMap k (Double k n) c) ∈ U)
    (ha : ∀ i, g (xyz k n i) ∈ U) (ht : g (t k n) ∈ U)
    (hu : ∀ i, g (X i) ∈ U) : ∀ a, g a ∈ U := by
  have hb (b : Base k n) : g (C b) ∈ U := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (Ideal.span {equation k 2 n 2}) b
    change g (C (KR.proj k 2 n 2 p)) ∈ U
    induction p using MvPolynomial.induction_on with
    | C c => exact hc c
    | add f h hf hh => rw [map_add, map_add, map_add]; exact U.add_mem hf hh
    | mul_X f i hf =>
      rw [map_mul, map_mul, map_mul]
      apply U.mul_mem hf
      fin_cases i
      · exact ha 0
      · exact ha 1
      · exact ha 2
      · exact ht
  intro a
  induction a using MvPolynomial.induction_on with
  | C b => exact hb b
  | add p q hp hq => rw [map_add]; exact U.add_mem hp hq
  | mul_X p i hp => rw [map_mul]; exact U.mul_mem hp (hu i)

variable {k n} {j r : ℕ}

/-- The map fixes the parameter and induces the identity on the three
named base functions modulo that parameter. -/
def Marked (f : Double k j →ₐ[k] Double k n) : Prop :=
  f (t k j) = t k n ∧ ∀ i, t k n ∣ f (xyz k j i) - xyz k n i

theorem Marked.trans {f : Double k j →ₐ[k] Double k n} {g : Double k r →ₐ[k] Double k j}
    (hf : Marked f) (hg : Marked g) : Marked (f.comp g) := by
  refine ⟨by rw [AlgHom.comp_apply, hg.1, hf.1], fun i => ?_⟩
  have h := map_dvd f (hg.2 i)
  rw [hf.1, map_sub] at h
  exact dvd_sub_trans h (hf.2 i)

/-- Generation off the exceptional fibre, with integral representatives. -/
def OpenStep (k : Type*) [CommRing k] (j n : ℕ) : Prop :=
  ∃ f : Double k j →ₐ[k] Double k n, Marked f ∧ Covers (t k n) f.toRingHom

/-- Global isomorphism preserving the three marked reductions. -/
def Step (k : Type*) [CommRing k] (j n : ℕ) : Prop := ∃ e : Double k j ≃ₐ[k] Double k n, Marked e.toAlgHom

theorem Step.refl (k : Type*) [CommRing k] (n : ℕ) : Step k n n :=
  ⟨AlgEquiv.refl, rfl, fun i => by simp⟩

theorem Step.toOpen (h : Step k j n) : OpenStep k j n := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.toAlgHom, he, fun b => ⟨0, e.symm b, ?_⟩⟩
  change e (e.symm b) = _
  rw [e.apply_symm_apply, pow_zero, one_mul]

theorem OpenStep.trans (h : OpenStep k r j) (h' : OpenStep k j n) : OpenStep k r n := by
  obtain ⟨f, hf, ho⟩ := h
  obtain ⟨g, hg, hp⟩ := h'
  refine ⟨g.comp f, hg.trans hf, ?_⟩
  have he : g.toRingHom (t k j) = t k n := hg.1
  have hco := ho.comp (g := g.toRingHom) (by rwa [he])
  rw [he] at hco
  exact hco

/-- A marked equivalence is literally an equivalence of algebras over the line. -/
theorem Step.overLine (h : Step k j n) :
    letI := lineAlgebra k (t k j)
    letI := lineAlgebra k (t k n)
    ∃ e : Double k j ≃ₐ[Polynomial k] Double k n,
      ∀ i, t k n ∣ e (xyz k j i) - xyz k n i := by
  obtain ⟨e, h₁, h₂⟩ := h
  let E := KorasRussell.overLine (t k j) (t k n) e h₁
  exact ⟨E, h₂⟩

theorem Step.polynomial (h : Step k 1 n) : PolynomialAt k (Base k n) 2 := by
  obtain ⟨e, _⟩ := h
  exact ⟨e.symm.trans (KR.exponentOneCylinder k 2 2 2)⟩

end KorasRussell.Stable
