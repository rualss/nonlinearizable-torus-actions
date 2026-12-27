module

public import KorasRussell.CyclicCovers.Curves.CurveAlgebra
public import KorasRussell.CyclicCovers.Curves.RationalFibre

/-!
# The two norm identities over a vertical prime

The norm over the marked function field detects the prime once. The
norm in the free coordinate detects its n-th power. Keeping both identities
also controls the equality case.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Polynomial IntermediateField

namespace KorasRussell.PolynomialCover.Curves

variable {K k L Ω R : Type*} [Field K] [Field k] [Field L] [Field Ω] [Field R]
  [Algebra K k] [Algebra K L] [Algebra K Ω] [Algebra k Ω] [IsScalarTower K k Ω]
  {p q d n : ℕ}

theorem positions_over_base {g : L[X]} {τ : k} (hτ : τ ≠ 0) (hg : 0 < g.natDegree)
    (φ : Base K p q d n →ₐ[K] L[X]) (hφ : φ (marked K p q d n) = g)
    (u : Base K p q d n) :
    positions K g (algebraMap k Ω τ) (φ ∘ coordinates K p q d n)
      (MvPolynomial.map (algebraMap k Ω) (substitute p q d n K hτ u)) =
      curveRight K g (algebraMap k Ω τ) (φ u) := by
  let t := algebraMap k Ω τ
  let A := curveRight K g t
  let B := curveLeft K g t
  let ρ := B.comp (IsScalarTower.toAlgHom K k Ω)
  let Y := φ ∘ coordinates K p q d n
  have H (P : MvPolynomial (Vars n) k) :
      positions K g t Y (MvPolynomial.map (algebraMap k Ω) P) =
        MvPolynomial.aevalTower ρ ((A.comp φ) ∘ coordinates K p q d n) P := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [positions,MvPolynomial.map_C,MvPolynomial.aevalTower_C,MvPolynomial.aevalTower_C]
      rfl
    | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
    | mul_X P i hp =>
      rw [map_mul,map_mul,map_mul,hp,MvPolynomial.map_X,positions,
        MvPolynomial.aevalTower_X,MvPolynomial.aevalTower_X]
      rfl
  have he : A.comp φ (marked K p q d n) = ρ τ := by
    rw [AlgHom.comp_apply,hφ]
    exact curveRight_eq hg
  exact (H _).trans (substitute_apply hτ ρ (A.comp φ) he u)

variable {ι : Type*} {g : L[X]} {τ : k} {Y : ι → L[X]} {P : MvPolynomial ι k}

omit [Algebra K k] [IsScalarTower K k Ω] in
theorem positions_norm (hg : 0 < g.natDegree) {f : L}
    (hP : positions K g (algebraMap k Ω τ) Y (MvPolynomial.map (algebraMap k Ω) P) =
      curveRight K g (algebraMap k Ω τ) (C f)) (c : k) :
    normMap K g (algebraMap k Ω τ) Y (MvPolynomial.map (algebraMap k Ω) (MvPolynomial.C c * P)) =
      (algebraMap k Ω c ^ g.natDegree) ⊗ₜ[K] (f ^ g.natDegree) := by
  let t := algebraMap k Ω τ
  have := (curveEquation_monic (K := K) (τ := t) hg).free_adjoinRoot
  change Algebra.norm _ (positions K g (algebraMap k Ω τ) Y _) = _
  rw [map_mul,map_mul,hP,MvPolynomial.map_C,positions,MvPolynomial.aevalTower_C,
    curveLeft_apply,curveRight_C,← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one,one_mul]
  change Algebra.norm _ (algebraMap (Ω ⊗[K] L) (Curve K g t) _) = _
  rw [Algebra.norm_algebraMap,curve_rank hg,Algebra.TensorProduct.tmul_pow]

variable {F M : Type*} [Field F] [Field M] [Algebra k F] [Algebra k R]
  [Algebra k M] [FiniteDimensional k F] [IsGalois k Ω] [IsAlgClosed K]

/-- Comparison for a finite subextension of the algebraic part. -/
theorem factor_norms (hg : 0 < g.natDegree) {f : L} (hf : f ≠ 0)
    (hP : positions K g (algebraMap k Ω τ) Y (MvPolynomial.map (algebraMap k Ω) P) =
      curveRight K g (algebraMap k Ω τ) (C f))
    (χ : MvPolynomial ι k →ₐ[k] R) (hk : ∀ a, χ a = 0 ↔ P ∣ a)
    (hfrac : ∀ x : R, ∃ a b, χ b ≠ 0 ∧ χ b * x = χ a)
    (i : Ω →ₐ[k] M) (j : R →ₐ[k] M) (s : F →ₐ[k] R)
    (σ₀ : F →ₐ[k] Ω) (hs : ∀ x, i (σ₀ x) = j (s x)) :
    ∃ (q : MvPolynomial ι F) (c : k) (a : Ω) (b : L) (r : K), c ≠ 0 ∧ a ≠ 0 ∧ r ≠ 0 ∧
      conjugateProduct k Ω q = MvPolynomial.map (algebraMap k Ω) (MvPolynomial.C c * P) ∧
      normMap K g (algebraMap k Ω τ) Y (MvPolynomial.map σ₀.toRingHom q) = a ⊗ₜ[K] b ∧
      algebraMap K L r * b ^ Fintype.card (F →ₐ[k] Ω) = f ^ g.natDegree := by
  have hn : P ≠ 0 := by
    intro he
    have := tensor_domain K Ω L
    have hd : (curveEquation K g (algebraMap k Ω τ)).degree ≠ 0 := by
      simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne
        (show (curveEquation K g (algebraMap k Ω τ)).natDegree ≠ 0 from
          by rw [curveEquation_degree hg]; exact hg.ne')
    rw [he,map_zero,map_zero,curveRight_C] at hP
    exact (unit_tensor (K := K) (one_ne_zero (α := Ω)) hf).ne_zero
      (AdjoinRoot.of.injective_of_degree_ne_zero hd (hP.symm.trans (map_zero _).symm))
  obtain ⟨q,c,hc,hq⟩ := norm_factor hn χ hk hfrac i j s σ₀ hs
  have hN := positions_norm hg hP c
  rw [← hq] at hN
  obtain ⟨a,b,r,ha,hr,he,hb⟩ :=
    conjugate_power σ₀ q (normMap K g (algebraMap k Ω τ) Y)
      (fun e ↦ normMap_equivariant e (e.commutes τ) Y)
      (pow_ne_zero _ ((map_eq_zero_iff _ (algebraMap k Ω).injective).not.mpr hc))
      (pow_ne_zero _ hf) hN
  exact ⟨q,c,a,b,r,hc,ha,hr,hq,he,hb⟩

end KorasRussell.PolynomialCover.Curves
