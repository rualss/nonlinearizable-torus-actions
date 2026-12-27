module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import KorasRussell.Derivations.Descent

/-!
# Transcendence degree from ordered flows

Use independent parameters for the successive polynomial flows. Any relation
on the image gives a relation on the ordered differential operators, hence on
every word in the distribution. Descent then proves algebraic independence
of the images of a relative transcendence basis.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

universe u

variable {B T : Type u} [CommRing B] [CommRing T] [Algebra B T]

section PolynomialStep
open Polynomial

variable {k : Type*} [Field k] [CharZero k] [Algebra k B]

/-- Passing to the coefficient of order n in the last time variable and
multiplying by n! gives the corresponding moment of the new field. -/
theorem orbit_coeff {D : Derivation k B B} (hn : LocallyNilpotent D)
    (f : B →+* T) {ι : Type u} [Fintype ι] (x c : ι → B)
    (h : ∑ i, algebraMap B T[X] (c i) *
      ((mapRingHom f).comp hn.flow.toRingHom) (x i) = 0) (n : ℕ) :
    ∑ i, algebraMap B T (c i) * f (D^[n] (x i)) = 0 := by
  have hh := congrArg (lcoeff T n) h
  simp only [map_sum, map_zero, lcoeff_apply, Polynomial.algebraMap_apply,
    RingHom.comp_apply, coe_mapRingHom, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, coeff_C_mul, coeff_map] at hh
  have hs := congrArg (fun y : T => n.factorial • y) hh
  simp only [Finset.smul_sum, ← mul_smul_comm, ← map_nsmul, hn.flow_coeff, smul_zero] at hs
  exact hs

/-- One tower of independent polynomial parameters detects every ordered moment.
The map f is a ring homomorphism, whereas the fixed coefficients come from
the structural map of the ambient polynomial tower. -/
theorem orderedOrbit [IsDomain B] (w : List (Derivation k B B))
    (hw : ∀ V ∈ w, LocallyNilpotent V) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra B A)
        (_ : FaithfulSMul B A) (f : B →+* A),
      Algebra.trdeg B A = w.length ∧
      ∀ (ι : Type u) [Fintype ι] (x c : ι → B), (∑ i, algebraMap B A (c i) * f (x i)) = 0 →
        ∀ v, Blocks w v → moment x c v = 0 := by
  induction w with
  | nil =>
    refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance,
      RingHom.id B, ?_, ?_⟩
    · simp [trdeg_eq_zero]
    · intro ι _ x c he v hv
      cases hv
      exact he
  | cons D w ih =>
    obtain ⟨hn, hw⟩ := List.forall_mem_cons.mp hw
    obtain ⟨A, hA, hd, ha, hf, f, ht, h⟩ := ih hw
    refine ⟨A[X], inferInstance, inferInstance, inferInstance, inferInstance,
      (mapRingHom f).comp hn.flow.toRingHom, ?_, ?_⟩
    · rw [← trdeg_add_eq B A, ht, Polynomial.trdeg_of_isDomain,
        List.length_cons, Nat.cast_add, Nat.cast_one]
    · intro ι _ x c he v hv
      cases hv with
      | @cons _ q _ n hq =>
        have hh := h ι (fun i => D^[n] (x i)) c (orbit_coeff hn f x c he n) q hq
        simpa only [moment, word_append, word_replicate] using hh

end PolynomialStep

section Independence
open MvPolynomial

/-- Independence of all finite linear systems implies independence of
arbitrary families of elements as algebra generators. -/
theorem liftIndependent (R : Type u) [CommRing R] [Algebra R B]
    (f : B →+* T) (hf : ∀ (ι : Type u) [Fintype ι] (x c : ι → B),
      LinearIndependent R x → (∑ i, algebraMap B T (c i) * f (x i)) = 0 → c = 0)
    {σ : Type u} (x : σ → B) (hx : AlgebraicIndependent R x) :
    AlgebraicIndependent B (f ∘ x) := by
  classical
  unfold AlgebraicIndependent
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hn
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hn
  let v : p.support → B := fun i => i.val.prod (fun j n => x j ^ n)
  have hl : LinearIndependent R v := by
    have hh := (basisMonomials σ R).linearIndependent.map'
      (MvPolynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr hx)
    have h' := hh.comp (fun i : p.support => i.val) Subtype.val_injective
    simpa only [Function.comp_def, AlgHom.toLinearMap_apply, coe_basisMonomials,
      aeval_monomial, map_one, one_mul, v] using h'
  let c : p.support → B := fun i => p.coeff i.val
  have he : ∑ i : p.support, algebraMap B T (c i) * f (v i) = 0 := by
    rw [MvPolynomial.as_sum p, map_sum, Finset.sum_subtype p.support (fun i => Iff.rfl)] at hp
    simpa only [c, v, aeval_monomial, map_finsuppProd, map_pow, Function.comp_apply] using hp
  exact (MvPolynomial.mem_support_iff.mp hd) (congrFun (hf p.support v c hl he) ⟨d, hd⟩)

end Independence

variable {k : Type u} [Field k] [CharZero k] [IsDomain B] [Algebra k B]

/-- An involutive frame of locally nilpotent derivations containing two such
fields in its rational span bounds the relative transcendence degree. -/
theorem trdeg_le_frame [UniqueFactorizationMonoid B] (D E : Derivation k B B)
    (hnD : LocallyNilpotent D) (hnE : LocallyNilpotent E)
    (w : List (Derivation k B B)) (hw : ∀ V ∈ w, LocallyNilpotent V)
    (hS : Involutive (distribution (letters w)))
    (hD : D ∈ distribution (letters w)) (hE : E ∈ distribution (letters w)) :
    Algebra.trdeg (common D E) B ≤ w.length := by
  obtain ⟨A, hA, hd, ha, hf, f, ht, h⟩ := orderedOrbit w hw
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (common D E) B
  have hl (ι : Type u) [Fintype ι] (x c : ι → B) (hx : LinearIndependent (common D E) x)
      (he : ∑ i, algebraMap B A (c i) * f (x i) = 0) : c = 0 :=
    wordRelation_zero hD hE hnD hnE hx (wordRelation_of_ordered w hS (h ι x c he))
  rw [← hs.cardinalMk_eq_trdeg, ← ht]
  exact (liftIndependent (common D E) f hl _ hs.1).cardinalMk_le_trdeg

end KorasRussell.LND
