module

public import KorasRussell.RelativeCancellation.Homogeneous
public import KorasRussell.RelativeCancellation.Shear

/-!
# Relative cancellation with a monomial residue

For F = U the correction G is arbitrary modulo its prescribed residue at
U = 0. A single shear restores the original marked pair. A global slice
then gives an actual conjugacy preserving both marked functions.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative

open Model

universe u

variable {k A : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing A] [Algebra k A]

theorem monomialResidue (m r n : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (G : Plane k)
    (hG : aeval ![Polynomial.X, (0 : Polynomial k)] G = Polynomial.X^(r-1))
    (e : MvPolynomial (Fin n) (Three k) ≃ₐ[k] MvPolynomial (Fin n) A)
    (a b : A) (ha : e (C (u k m)) = C a) (hb : e (C (v m Polynomial.X G)) = C b) :
    ∃ φ : Three k ≃ₐ[k] A, φ (u k m) = a ∧ φ (v m Polynomial.X G) = b := by
  obtain ⟨H,hH⟩ := Model.decompose G hG
  let ψ := shear m H
  let φ := (mapAlgEquiv (Fin n) ψ).trans e
  have he (f : Three k) : φ (C f) = e (C (ψ f)) := by
    unfold φ
    rw [AlgEquiv.trans_apply, mapAlgEquiv_apply, map_C]
    rfl
  have hu : ψ (u k m) = u k m := shear_u _ _
  have hv : ψ (v m Polynomial.X (X 0^(r-1))) = v m Polynomial.X G := by
    unfold ψ
    rw [shear_v, Polynomial.aeval_X, ← hH]
  obtain ⟨χ,hχ,hχ'⟩ := homogeneousCancellation m r n hm hr φ a b
    (by rw [he,hu,ha]) (by rw [he,hv,hb])
  refine ⟨ψ.symm.trans χ,?_,?_⟩
  · rw [AlgEquiv.trans_apply, ψ.symm_apply_eq.mpr hu.symm, hχ]
  · rw [AlgEquiv.trans_apply, ψ.symm_apply_eq.mpr hv.symm, hχ']

section Slice

open Polynomial

def single (k A : Type u) [Field k] [CommRing A] [Algebra k A] :
    MvPolynomial (Fin 1) A ≃ₐ[k] A[X] :=
  (MvPolynomial.uniqueAlgEquiv A (Fin 1)).restrictScalars k

omit [CharZero k] [IsAlgClosed k] in
theorem single_C (a : A) :
    single k A (MvPolynomial.C a) = Polynomial.C a :=
  (MvPolynomial.uniqueAlgEquiv A (Fin 1)).commutes a

theorem monomialSlice (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) (G : Plane k)
    (hG : MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial k)] G = Polynomial.X^(r-1))
    (D : Derivation k (Polynomial (Three k)) (Polynomial (Three k))) (s : Polynomial (Three k))
    (hn : LND.LocallyNilpotent D) (hs : D s = 1) (hu : D (Polynomial.C (u k m)) = 0)
    (hv : D (Polynomial.C (v m Polynomial.X G)) = 0) :
    ∃ φ : Polynomial (Three k) ≃ₐ[k] Polynomial (Three k),
      φ Polynomial.X = s ∧ φ (Polynomial.C (u k m)) = Polynomial.C (u k m) ∧
      φ (Polynomial.C (v m Polynomial.X G)) = Polynomial.C (v m Polynomial.X G) ∧
      ∀ p, D (φ p) = φ (Polynomial.derivative p) := by
  let R := LND.constants D
  let α := (LND.sliceEquiv hn hs).restrictScalars k
  let a : R := ⟨_,hu⟩
  let b : R := ⟨_,hv⟩
  let e := ((single k (Three k)).trans α.symm).trans (single k R).symm
  have hα (x : R) : α (Polynomial.C x) = (x : Polynomial (Three k)) :=
    Polynomial.aeval_C _ _
  have he (x : Three k) (t : R) (ht : Polynomial.C x = (t : Polynomial (Three k))) :
      e (MvPolynomial.C x) = MvPolynomial.C t := by
    unfold e
    rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq, AlgEquiv.trans_apply,
      single_C, single_C, AlgEquiv.symm_apply_eq, hα, ht]
  obtain ⟨χ,hχ,hχ'⟩ := monomialResidue m r 1 hm hr G hG e a b (he _ _ rfl) (he _ _ rfl)
  let φ := (Polynomial.mapAlgEquiv χ).trans α
  have hφ (p : Polynomial (Three k)) : φ p = α (p.map χ.toAlgHom.toRingHom) := rfl
  have hC (t : Three k) : φ (Polynomial.C t) = (χ t : Polynomial (Three k)) := by
    rw [hφ, Polynomial.map_C]
    exact hα _
  refine ⟨φ,?_,?_,?_,fun p => ?_⟩
  · rw [hφ,Polynomial.map_X]
    exact Polynomial.aeval_X _
  · rw [hC,hχ]
  · rw [hC,hχ']
  · rw [hφ,hφ,← Polynomial.derivative_map]
    exact LND.sliceEquiv_conjugates hn hs _

end Slice
end KorasRussell.Relative
