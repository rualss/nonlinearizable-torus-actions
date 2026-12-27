module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import KorasRussell.Derivations.BracketDefinitions
public import KorasRussell.Derivations.Slice

/-!
# Bounding the rank of derivations

In characteristic zero the kernel of a derivation on a domain is algebraically
closed in the domain. A derivation killing a subalgebra is therefore determined
by its values on any relative transcendence basis.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.LND

universe u

variable {k B : Type u} [Field k] [CharZero k] [CommRing B] [IsDomain B] [Algebra k B]

/-- Restrict the coefficient ring to any subalgebra of constants. -/
def overSubalgebra {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
    (D : Derivation k B B) (A : Subalgebra k B) (h : A ≤ constants D) :
    Derivation A B B where
  toFun := D
  map_add' := map_add D
  map_smul' c x := by
    change D ((c : B) * x) = (c : B) * D x
    rw [D.leibniz, show D (c : B) = 0 from h c.property, smul_zero, add_zero, smul_eq_mul]
  map_one_eq_zero' := D.map_one_eq_zero
  leibniz' := D.leibniz

theorem kills_algebraic {R : Type u} [CommRing R] [Algebra R B] [FaithfulSMul R B]
    [HasUniqueDiv R] (D : Derivation R B B) {x : B} (hx : IsAlgebraic R x) : D x = 0 := by
  by_contra hn
  obtain ⟨p, hp, he⟩ := hx
  induction p using WellFounded.induction (measure (fun f : R[X] => f.natDegree)).wf with
  | h p ih =>
    by_cases hd : derivative p = 0
    · rw [eq_C_of_derivative_eq_zero hd, aeval_C] at he
      have hh := (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R B)).mp he
      exact hp (by rw [eq_C_of_derivative_eq_zero hd, hh, map_zero])
    have hh := D.map_aeval p x
    rw [he, map_zero, smul_eq_mul, eq_comm, mul_eq_zero] at hh
    exact ih (derivative p) (natDegree_derivative_lt (derivative_ne_zero.mp hd))
      hd (hh.resolve_right hn)

theorem kills_of_basis (D : Derivation k B B) {A : Subalgebra k B}
    (h : A ≤ constants D) {ι : Type u} {x : ι → B} (hx : IsTranscendenceBasis A x)
    (hz : ∀ i, D (x i) = 0) : D = 0 := by
  let C := Algebra.adjoin A (Set.range x)
  let F := overSubalgebra D A h
  have hc : C ≤ constants F := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact hz i
  have : HasUniqueDiv ↥C := HasUniqueDiv.of_isTorsionFree k ↥C
  ext b
  exact kills_algebraic (overSubalgebra F C hc) (hx.isAlgebraic.isAlgebraic b)

/-- A submodule of derivations annihilating the same algebra has rank at most
the relative transcendence degree, when the latter is finite. -/
theorem rank_le_trdeg (M : Submodule B (Derivation k B B)) (R : Subalgebra k B)
    (hf : Algebra.trdeg R B < Cardinal.aleph0) (h : ∀ V ∈ M, R ≤ constants V) :
    Module.rank B M ≤ Algebra.trdeg R B := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R B
  have : Finite s := Cardinal.mk_lt_aleph0_iff.mp (hs.cardinalMk_eq_trdeg.trans_lt hf)
  let : Fintype s := Fintype.ofFinite s
  let f : M →ₗ[B] (s → B) :=
    { toFun := fun V x => V.val x.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro V hV
    exact Subtype.ext (kills_of_basis V.val (h _ V.property) hs (fun i => congrFun hV i))
  rw [← hs.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
  exact (f.rank_le_of_injective hi).trans_eq rank_fun'

variable (D E : Derivation k B B)

omit [CharZero k] [IsDomain B] in
theorem bracketFields_kill (V : Derivation k B B) (hV : V ∈ bracketFields D E) :
    common D E ≤ constants V := by
  intro b hb
  obtain ⟨hd, he⟩ := mem_common.mp hb
  simp only [bracketFields, Set.mem_insert_iff, Set.mem_singleton_iff] at hV
  rcases hV with rfl | rfl | rfl | rfl | rfl <;>
    simp only [mem_constants, Derivation.commutator_apply, hd, he, map_zero, sub_zero]

theorem bracketRank_le (hf : Algebra.trdeg (common D E) B < Cardinal.aleph0) :
    bracketRank D E ≤ Algebra.trdeg (common D E) B := by
  apply rank_le_trdeg _ _ hf
  intro V hV b hb
  rw [mem_constants]
  induction hV using Submodule.span_induction with
  | mem W hw => exact bracketFields_kill D E W hw hb
  | zero => simp
  | add W Z _ _ hw hz => rw [add_apply, hw, hz, add_zero]
  | smul a W _ hw => rw [smul_apply, hw, smul_zero]

end KorasRussell.LND
