module

public import KorasRussell.Actions.Cyclic
public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # The coordinate ring and the spectrum of the fixed scheme -/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions.Action
open Torus MvPolynomial

variable {n m r : ℕ} (A : Action n m) (g : GroupT m ℂ)

def fixedIdeal : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (Set.range fun i : Fin n =>
    A.act (constant (MvPolynomial (Fin n) ℂ) g) X i - X i)

abbrev FixedRing := MvPolynomial (Fin n) ℂ ⧸ A.fixedIdeal g

theorem fixed_iff {R : Type} [CommRing R] [Algebra ℂ R] (p : Space n R) :
    A.act (constant R g) p = p ↔
      A.fixedIdeal g ≤ RingHom.ker (aeval (R := ℂ) p).toRingHom := by
  have he := A.natural (aeval p) (constant (MvPolynomial (Fin n) ℂ) g) X
  rw [map_constant,show aeval (R := ℂ) p ∘ X = p from funext (aeval_X p)] at he
  rw [fixedIdeal, Ideal.span_le, Set.range_subset_iff, ← he, funext_iff]
  apply forall_congr'
  intro i
  change _ ↔ aeval (R := ℂ) p (_ - _) = 0
  rw [map_sub,aeval_X,sub_eq_zero]
  rfl

theorem fixed_quotient :
    let π := Ideal.Quotient.mkₐ ℂ (A.fixedIdeal g)
    A.act (constant _ g) (π ∘ X) = π ∘ X := by
  intro π
  rw [fixed_iff]
  have h : aeval (π ∘ X) = π := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    rfl
  rw [h]
  exact (Ideal.Quotient.mkₐ_ker ℂ _).ge

/-- Every idempotent detected on all fixed points comes from the fixed
ring itself. The two evaluations witness a proper nonempty clopen. -/
theorem DisconnectedCyclic.spectrum {A : Action n m} (h : A.DisconnectedCyclic r) :
    ∃ g : GroupT m ℂ, IsPrimitiveRoot g r ∧ ¬ PreconnectedSpace (PrimeSpectrum (A.FixedRing g)) := by
  obtain ⟨g,F,hg,hF,⟨p,hp,hp'⟩,q,hq,hq'⟩ := h
  refine ⟨g,hg,?_⟩
  let π := Ideal.Quotient.mkₐ ℂ (A.fixedIdeal g)
  let e := π F
  have hi : IsIdempotentElem e := by
    have H := hF _ (fixed_quotient A g)
    have hπ : aeval (π ∘ X) = π := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [aeval_X]
      rfl
    change aeval (π ∘ X) F ^ 2 = aeval (π ∘ X) F at H
    rw [hπ,sq] at H
    exact H
  have hs : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (A.FixedRing g))) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e,hi,rfl⟩
  have point (v : Space n ℂ) (hv : A.act g v = v) :
      ∃ z : PrimeSpectrum (A.FixedRing g), e ∈ z.asIdeal ↔ aeval v F = 0 := by
    have hk := (A.fixed_iff g v).mp (by rwa [constant_self])
    let f := Ideal.Quotient.liftₐ (A.fixedIdeal g) (aeval v) (fun _ hx => hk hx)
    exact ⟨⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩, Iff.rfl⟩
  obtain ⟨z,hz⟩ := point p hp
  obtain ⟨w,hw⟩ := point q hq
  intro hconn
  have hn : (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (A.FixedRing g))).Nonempty :=
    ⟨w,(PrimeSpectrum.mem_basicOpen e w).mpr (fun he => one_ne_zero (hq'.symm.trans (hw.mp he)))⟩
  have hu := hs.eq_univ hn
  have hm : z ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (A.FixedRing g))) := by
    rw [hu]
    exact Set.mem_univ _
  exact (PrimeSpectrum.mem_basicOpen e z).mp hm (hz.mpr hp')

/-- Fixed under the whole torus over a test algebra. The point we
construct is already singled out by a single complex torus element. -/
def FixedOver {R : Type} [CommRing R] [Algebra ℂ R] (p : Space n R) : Prop :=
  ∀ g, A.act g p = p

end KorasRussell.Actions.Action

namespace KorasRussell.Actions
open Torus

variable {q d n m : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]

theorem constant_weight {w : ℤ} (hw : w ≠ 0) {x : R}
    (h : χ (Units.map (Algebra.ofId ℂ R).toRingHom.toMonoidHom twoUnit) w * x = x) :
    x = 0 := by
  have hn : χ twoUnit w ≠ 1 := fun e => one_ne_zero (fixed_zero hw (by rw [e,one_mul]))
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map (Algebra.ofId ℂ R)
  rw [map_sub,map_one,χ.map] at hu
  exact hu.mul_right_eq_zero.mp (by rw [sub_mul,one_mul,h,sub_self])

theorem fixed_over (e : Chart q d n m) (hq : 0 < q) (hd : 2 ≤ d) (R : Type)
    [CommRing R] [Algebra ℂ R] : ∃! p : Space n R, (action e).FixedOver p := by
  refine ⟨(chart e).symm (origin q d m hq R), fun g => ?_, fun p h => ?_⟩
  · rw [act_unchart,origin_fixed]
  have he : act (constant R (twoUnit, fun _ => twoUnit)) (chart e p) = chart e p := by
    rw [← chart_act,h _]
  apply (chart e).eq_symm_apply.mpr
  apply Prod.ext
  · exact Point.ext
      (constant_weight (w := 2*q) (by omega) (congrArg (fun z => z.1.x) he))
      (constant_weight (wy_ne q d hq hd) (congrArg (fun z => z.1.y) he))
      (constant_weight (w := q) (by omega) (congrArg (fun z => z.1.z) he))
      (constant_weight (w := 2) (by decide) (congrArg (fun z => z.1.t) he))
  · funext i
    exact constant_weight (w := 1) (by decide) (by
      rw [χ,zpow_one]
      exact congrArg (fun z => z.2 i) he)

end KorasRussell.Actions
