module

public import KorasRussell.Actions.Classification
public import KorasRussell.Actions.Line
public import KorasRussell.Actions.Orbit
public import KorasRussell.Actions.Polynomial
public import KorasRussell.Actions.FixedScheme

/-!
# Complexity two on affine n-space in every dimension at least five

The double-cylinder theorem supplies actual affine-space charts.
Changing either odd exponent or modification exponent gives an infinite
family. The last theorem states separately what follows at an arbitrary
positive polynomial stabilization level.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus

variable {q d n m : ℕ}

/-- The fixed subscheme of a generator represents fixed points of
the finite cyclic subgroup. -/
def Action.CyclicSpectrum (A : Action n m) (r : ℕ) : Prop :=
  ∃ g : GroupT m ℂ, IsPrimitiveRoot g r ∧ ¬ PreconnectedSpace (PrimeSpectrum (A.FixedRing g))

/-- Dimension of the closure of the complex orbit on a nonempty
principal open in affine space. -/
def Action.OrbitDimensions (A : Action n m) : Prop :=
  ∃ F : MvPolynomial (Fin n) ℂ, (∃ p : Space n ℂ, MvPolynomial.aeval p F ≠ 0) ∧
    ∀ p : Space n ℂ, MvPolynomial.aeval p F ≠ 0 →
      ringKrullDim (A.OrbitRing p) = ↑(m+1) ∧
      ringKrullDim (A.OrbitRing p) + 2 = ringKrullDim (MvPolynomial (Fin n) ℂ)

/-- The properties of each action, including the order of the
obstructing element. -/
def Action.NonlinearExample (A : Action n m) (q : ℕ) : Prop :=
  A.Regular ∧ A.Effective ∧ A.GenericallyFree ∧ A.ComplexityTwo ∧ A.OrbitDimensions ∧
  (∃! p, A.Fixed p) ∧ (∀ (R : Type) [CommRing R] [Algebra ℂ R], ∃! p : Space n R, A.FixedOver p) ∧
  A.DisconnectedCyclic (2*q) ∧ A.CyclicSpectrum (2*q) ∧ ¬ A.Linearizable

theorem properties (e : Chart q d n m) (ho : Odd q) (hq : 3 ≤ q) (hd : 2 ≤ d) (hn : m+3=n) :
    (action e).NonlinearExample q := by
  have hf := generically_free e ho
  have hc := disconnected e (by omega) hd
  have hdim := hf.complexity hn
  exact ⟨(action e).regular,effective e ho,hf,hdim,hdim.krull hn,fixed e ho.pos hd,
    fun R _ _ => fixed_over e ho.pos hd R,hc,hc.spectrum,hc.not_linearizable⟩

/-- Members of a family of actions are separated even allowing an arbitrary
automorphism of the torus of complex points. -/
def Action.Separated (A : ℕ → Action n m) : Prop :=
  ∀ i j : ℕ, (A i).Conjugate (A j) ∨ (A i).ImagesConjugate (A j) → i = j

theorem varying_odd (n d : ℕ) (hn : 5 ≤ n) (hd : 2 ≤ d) :
    ∃ A : ℕ → Action n (n-3),
      (∀ i, (A i).NonlinearExample (2*i+3) ∧ ∃ e : Chart (2*i+3) d n (n-3), A i = action e) ∧
      Action.Separated A := by
  have ho (i : ℕ) : Odd (2*i+3) := ⟨i+1,by omega⟩
  let e (i : ℕ) := (chart_exists (2*i+3) d n (n-3) (ho i) hd (by omega) (by omega)).some
  refine ⟨fun i => action (e i),fun i =>
    ⟨properties (e i) (ho i) (by omega) hd (by omega),e i,rfl⟩,?_⟩
  intro i j h
  have H := classification (e i) (e j) (ho i) (by omega) hd (ho j) (by omega) hd
  have he := h.elim H.1.mp H.2.mp
  omega

theorem varying_modification (q n : ℕ) (ho : Odd q) (hq : 3 ≤ q)
    (h : ∀ i : ℕ, Nonempty (Chart q (i+2) n (n-3))) (hn : 3 ≤ n) :
    ∃ A : ℕ → Action n (n-3),
      (∀ i, (A i).NonlinearExample q ∧ ∃ e : Chart q (i+2) n (n-3), A i = action e) ∧
      Action.Separated A := by
  let e (i : ℕ) := (h i).some
  refine ⟨fun i => action (e i),fun i =>
    ⟨properties (e i) ho hq (by omega) (by omega),e i,rfl⟩,?_⟩
  intro i j hij
  have H := classification (e i) (e j) ho hq (by omega) ho hq (by omega)
  have he := hij.elim H.1.mp H.2.mp
  omega

/-- The fixed-q statement of Corollary 9 with the unconditional bound. -/
theorem fixed_odd (q n : ℕ) (ho : Odd q) (hq : 3 ≤ q) (hn : 5 ≤ n) :
    ∃ A : ℕ → Action n (n-3),
      (∀ i, (A i).NonlinearExample q ∧ ∃ e : Chart q (i+2) n (n-3), A i = action e) ∧
      Action.Separated A :=
  varying_modification q n ho hq (fun i =>
    chart_exists q (i+2) n (n-3) ho (by omega) (by omega) (by omega)) (by omega)

/-- For every n ≥ 5 there are infinitely many regular, effective
complexity-two actions of a torus of rank n−2 on affine n-space.
Their images are pairwise nonconjugate. The proof fixes d = 2. -/
theorem complexity_two (n : ℕ) (hn : 5 ≤ n) :
    (n-3)+1 = n-2 ∧
    ∃ A : ℕ → Action n (n-3),
      (∀ i, (A i).Regular ∧ (A i).Effective ∧ (A i).GenericallyFree ∧ (A i).ComplexityTwo ∧
        (A i).OrbitDimensions ∧ (∃! p, (A i).Fixed p) ∧
        (∀ (R : Type) [CommRing R] [Algebra ℂ R], ∃! p : Space n R, (A i).FixedOver p) ∧
        (A i).DisconnectedCyclic (2*(2*i+3)) ∧
        (A i).CyclicSpectrum (2*(2*i+3)) ∧ ¬ (A i).Linearizable) ∧
      ∀ i j, (A i).Conjugate (A j) ∨ (A i).ImagesConjugate (A j) → i = j := by
  obtain ⟨A,hA,h⟩ := varying_odd n 2 hn (by decide)
  exact ⟨by omega,A,fun i => (hA i).1,h⟩

/-- Version at the exact common stabilization threshold. The threshold
is one or two. In particular no unconditional assertion for n = 4
is made here. -/
theorem at_threshold (q : ℕ) (ho : Odd q) (hq : 3 ≤ q) :
    ∃ s : ℕ, (s = 1 ∨ s = 2) ∧
      (∀ d : ℕ, 2 ≤ d → ∀ m : ℕ, PolynomialAt ℂ (KR ℂ 2 q d) m ↔ s ≤ m) ∧
      ∀ n : ℕ, 3+s ≤ n → ∃ A : ℕ → Action n (n-3),
        (∀ i, (A i).NonlinearExample q ∧ ∃ e : Chart q (i+2) n (n-3), A i = action e) ∧
        Action.Separated A := by
  obtain ⟨s,hs,h⟩ := stabilizationThreshold ℂ q ho hq
  refine ⟨s,hs,h,fun n hn => varying_modification q n ho hq ?_ (by omega)⟩
  intro i
  have he := (h (i+2) (by omega) (n-3)).mpr (by omega)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ n)] at he
  exact he

end KorasRussell.Actions
