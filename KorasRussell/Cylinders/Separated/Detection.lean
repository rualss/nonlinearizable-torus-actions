module

public import KorasRussell.Cylinders.MovingRank
public import KorasRussell.Derivations.Conjugation
public import KorasRussell.Cylinders.Separated.Form

/-!
# Detecting coefficient primes by derivations

The intersection of the kernels of the original translation and the
coefficientwise lifts of the threefold derivations is k[x]. When x has
positive degree in a new free variable, this intersection contains no
prime of the new coefficient algebra.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.LND
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Separated

def Detects (k : Type*) {T : Type*} [Field k] [CommRing T] [Algebra k T] (x : T[X]) : Prop :=
  ∀ f : T, Prime f → ∃ D : Derivation k T[X] T[X], D x = 0 ∧ ¬ C f ∣ D (C f)

variable {k A T : Type*} [Field k] [CommRing A] [CommRing T] [Algebra k A] [Algebra k T]

theorem coefficient_nilpotent {D : Derivation k A A} (hn : LocallyNilpotent D) :
    LocallyNilpotent (coeffDer D) := by
  intro P
  change Killed (coeffDer D) P
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => exact hp.add hq
  | monomial n c =>
    obtain ⟨m,hm⟩ := hn c
    have h : Function.Semiconj (monomial (R := A) n) D (coeffDer D) :=
      fun c => (coeffDer_monomial D n c).symm
    exact ⟨m, by rw [← h.iterate_right m _, hm, map_zero]⟩

private theorem fixed_coefficient [CharZero k] [IsDomain T] {x : A[X]} {f : T}
    (φ : A[X] ≃ₐ[k] T[X])
    (h : ∀ D : Derivation k T[X] T[X], D (φ x) = 0 → C f ∣ D (C f))
    {D : Derivation k A[X] A[X]} (hn : LocallyNilpotent D) (hx : D x = 0) :
    D (φ.symm (C f)) = 0 := by
  obtain ⟨E, hnE, he⟩ := pullback_lnd φ.symm hn
  have heX : E (φ x) = 0 := by
    apply φ.symm.injective
    rw [he _, AlgEquiv.symm_apply_apply, hx, map_zero]
  rw [← he _, noLogDerivative E hnE _ (h E heX), map_zero]

private theorem degree_constant [IsDomain T] {x : T[X]} (hx : 0 < x.natDegree)
    {f : T} (hf : Prime f) (Q : k[X]) (he : aeval x Q = C f) : False := by
  have hu : (Q.map (algebraMap k T)).comp x = C f := by
    rw [comp_eq_aeval, aeval_map_algebraMap, he]
  have hdeg := congrArg natDegree hu
  rw [natDegree_comp, natDegree_C, natDegree_map] at hdeg
  have hz := (Nat.mul_eq_zero.mp hdeg).resolve_right hx.ne'
  rw [eq_C_of_natDegree_eq_zero hz, aeval_C, algebraMap_apply] at he
  have hv := C_injective he
  have hn : Q.coeff 0 ≠ 0 := by intro h; rw [h, map_zero] at hv; exact hf.ne_zero hv.symm
  exact hf.not_isUnit (hv ▸ (isUnit_iff_ne_zero.mpr hn).map (algebraMap k T))

variable [CharZero k] [IsDomain T] {p q d : ℕ}

theorem detection (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (φ : Polynomial (KR k p q d) ≃ₐ[k] T[X])
    (hx : 0 < (φ (C (KR.x k p q d))).natDegree) : Detects k (φ (C (KR.x k p q d))) := by
  intro f hf
  by_contra! h
  let R := KR k p q d
  let u := φ.symm (C f)
  have he : derivative u = 0 :=
    fixed_coefficient φ h (translation_nilpotent k R) derivative_C
  have : HasUniqueDiv R := HasUniqueDiv.of_isTorsionFree k R
  let r := u.coeff 0
  have hu : φ.symm (C f) = C r := eq_C_of_derivative_eq_zero he
  have hkill (D : Derivation k R R) (hn : LocallyNilpotent D) : D r = 0 := by
    have hC (s : R) : coeffDer D (C s) = C (D s) := by
      simpa only [monomial_zero_left] using coeffDer_monomial D 0 s
    have hz : coeffDer D (C (KR.x k p q d)) = 0 := by
      rw [hC, kr_lnd_x k p q d hp hq hc hd D hn, map_zero]
    have ht := fixed_coefficient φ h (coefficient_nilpotent hn) hz
    rwa [hu, hC, C_eq_zero] at ht
  have hr : r ∈ Algebra.adjoin k ({KR.x k p q d} : Set R) := by
    change r ∈ (Algebra.adjoin k ({KR.x k p q d} : Set R) : Set R)
    rw [← makarLimanov k p q d hp hq hc hd]
    exact hkill
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
  obtain ⟨Q,hQ⟩ := hr
  apply degree_constant hx hf Q
  let ψ := CAlgHom (R := k) (A := R)
  have hv : aeval (C (KR.x k p q d)) Q = C r :=
    (aeval_algHom_apply ψ _ _).trans (congrArg ψ hQ)
  rw [aeval_algHom_apply, hv, ← hu, AlgEquiv.apply_symm_apply]

end KorasRussell.Cylinders.Separated
