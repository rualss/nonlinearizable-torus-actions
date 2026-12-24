module

public import Torus.Ring
public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Reflection criterion

We obtain the multiplicity of the negative eigenvalue from divisibility,
without a dimension computation for the branch locus.
-/

@[expose] public section

noncomputable section
namespace Torus

open MvPolynomial

/-- A coordinate is the image of one indeterminate under a change of coordinates. -/
def IsCoordinate (f : B) : Prop := ∃ (j : B ≃ₐ[ℂ] B) (i : Fin 4), j (X i) = f

/-- A surjective endomorphism of a Noetherian ring is injective:
the kernels of its powers stabilize. -/
theorem hopfian {A : Type*} [CommRing A] [IsNoetherianRing A]
    (g : A →+* A) (hs : Function.Surjective g) : Function.Injective g := by
  let I (n : ℕ) := RingHom.ker (g ^ n)
  have step (n : ℕ) : I n ≤ I (n+1) := by
    intro x hx
    change (g ^ n) x = 0 at hx
    change (g ^ (n+1)) x = 0
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply, hx, map_zero]
  let chain : ℕ →o Ideal A := ⟨I, monotone_nat_of_le_succ step⟩
  let : WellFoundedGT (Ideal A) := IsNoetherian.wf (inferInstance : IsNoetherian A A)
  obtain ⟨n, hn⟩ := WellFoundedGT.monotone_chain_condition chain
  have surj (m : ℕ) : Function.Surjective (g^m) := by
    induction m with
    | zero => rw [pow_zero]; exact Function.surjective_id
    | succ m ih => rw [pow_succ']; exact hs.comp ih
  rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
  intro y hy
  obtain ⟨x, rfl⟩ := surj n y
  have h : x ∈ chain (n+1) := by
    change (g ^ (n+1)) x = 0
    rw [pow_succ', RingHom.coe_mul, Function.comp_apply]
    exact hy
  rw [← hn _ (Nat.le_succ n)] at h
  exact h

theorem coordinate_iff_generates (f : B) :
    IsCoordinate f ↔ ∃ (g : B →ₐ[ℂ] B) (i : Fin 4),
      Function.Surjective g ∧ g (X i) = f := by
  constructor
  · rintro ⟨j,i,h⟩
    exact ⟨j.toAlgHom,i,j.surjective,h⟩
  · rintro ⟨g,i,hg,h⟩
    exact ⟨AlgEquiv.ofBijective g ⟨hopfian g.toRingHom hg,hg⟩,i,h⟩

namespace Cover

variable {f : B}

/-- Polynomial coordinates consisting of eigenvectors of the involution. -/
def HasEigenCoordinates (f : B) : Prop :=
  ∃ j : B ≃ₐ[ℂ] Cover f, ∀ i, star (j (X i)) = j (X i) ∨ star (j (X i)) = -j (X i)

theorem star_t : star (t f) = -t f := by
  apply QuadraticAlgebra.ext <;> simp [t]

theorem star_base (x : B) : star (base f x) = base f x := by
  apply QuadraticAlgebra.ext <;> simp [base]

theorem eigencoordinates_of_coordinate (hf : IsCoordinate f) : HasEigenCoordinates f := by
  obtain ⟨j,i,hf⟩ := hf
  let g : B →ₐ[ℂ] Cover f := aeval fun k => if k = i then t f else base f (j (X k))
  let s : B →ₐ[ℂ] B := aeval fun k => if k = i then X i ^ 2 else X k
  have hs : s (X i) = X i ^ 2 := by simp [s]
  have hgs : g.comp s = (base f).comp j.toAlgHom := by
    apply algHom_ext
    intro k
    by_cases h : k = i
    · subst k
      simp only [AlgHom.comp_apply, hs, map_pow, AlgEquiv.coe_toAlgHom, hf]
      simp [g]
    · simp [s, g, h]
  let h := eval (f := f) (s.comp j.symm.toAlgHom) (X i) (by simp [← hf, hs])
  have hg : h.comp g = AlgHom.id ℂ B := by
    apply algHom_ext
    intro k
    by_cases hk : k = i <;> simp [h, g, hk, s]
  have gh : g.comp h = AlgHom.id ℂ (Cover f) := by
    apply hom_ext
    · intro k
      simp only [h, AlgHom.comp_apply, eval_base, AlgHom.id_apply, AlgEquiv.coe_toAlgHom]
      have h' := DFunLike.congr_fun hgs (j.symm (X k))
      simpa using h'
    · simp [g, h]
  refine ⟨AlgEquiv.ofAlgHom g h gh hg, fun k => ?_⟩
  by_cases hk : k = i
  · right
    simp [g, hk, star_t]
  · left
    simp [g, hk, star_base]

theorem odd_is_multiple {v : Cover f} (hv : star v = -v) :
    v = base f v.im * t f := by
  have h : v.re = 0 := by
    have := congrArg QuadraticAlgebra.re hv
    apply neg_eq_self.mp; simpa using this.symm
  simpa only [h, map_zero, zero_add] using (decompose v).symm

theorem even_im_zero {v : Cover f} (hv : star v = v) : v.im = 0 := by
  apply neg_eq_self.mp; simpa using congrArg QuadraticAlgebra.im hv

theorem not_unit_t (hf : ¬IsUnit f) : ¬IsUnit (t f) := by
  intro ht
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp ht
  apply hf
  exact IsUnit.of_mul_eq_one v.im (by have he := congrArg QuadraticAlgebra.re hv; change _ = (1 : B) at he; simpa [t] using he)

theorem one_odd_coordinate (hf : ¬IsUnit f) (j : B ≃ₐ[ℂ] Cover f)
    (hj : ∀ i, star (j (X i)) = j (X i) ∨ star (j (X i)) = -j (X i)) :
    ∃ i, star (j (X i)) = -j (X i) ∧ ∀ k, k ≠ i → star (j (X k)) = j (X k) := by
  have ex : ∃ i, star (j (X i)) ≠ j (X i) := by
    by_contra! h
    let σ : Cover f ≃ₐ[ℂ] Cover f := QuadraticAlgebra.starAlgEquiv.restrictScalars ℂ
    have he : σ.toAlgHom.comp j.toAlgHom = j.toAlgHom := algHom_ext h
    have ht : star (t f) = t f := by
      have hh : σ (j (j.symm (t f))) = j (j.symm (t f)) := DFunLike.congr_fun he _
      rw [j.apply_symm_apply] at hh
      exact hh
    rw [star_t] at ht
    have hi := congrArg QuadraticAlgebra.im ht
    exact one_ne_zero (neg_eq_self.mp (by simpa [t] using hi : -(1:B) = 1))
  obtain ⟨i,hi⟩ := ex
  have dvd (k : Fin 4) (h : star (j (X k)) = -j (X k)) : j.symm (t f) ∣ X k := by
    have h' : t f ∣ j (X k) := ⟨_, (odd_is_multiple h).trans (mul_comm _ _)⟩
    simpa using map_dvd j.symm h'
  have hn : ¬IsUnit (j.symm (t f)) := fun h =>
    not_unit_t hf (by simpa using h.map j)
  have ho := (hj i).resolve_left hi
  refine ⟨i,ho,fun k hk => (hj k).resolve_right (fun h => hk ?_)⟩
  have ha := (prime_X.irreducible.dvd_iff.mp (dvd k h)).resolve_left hn
  exact X_dvd_X.mp (ha.dvd.trans (dvd i ho))

private theorem scalar_odd (hf : ¬IsUnit f) (j : B ≃ₐ[ℂ] Cover f)
    (i : Fin 4) (hi : star (j (X i)) = -j (X i)) :
    ∃ c : ℂ, (j (X i)).im = C c := by
  let v := j (X i)
  have he : X i = j.symm (base f v.im) * j.symm (t f) := by
    rw [← map_mul, ← odd_is_multiple hi, j.symm_apply_apply]
  have hu : IsUnit (base f v.im) := by
    rcases prime_X.irreducible.isUnit_or_isUnit he with h|h
    · simpa using h.map j
    · exact (not_unit_t hf (by simpa using h.map j)).elim
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
  have hv : IsUnit v.im := by
    apply IsUnit.of_mul_eq_one w.re
    have hh := congrArg QuadraticAlgebra.re hw
    change _ = (1 : B) at hh
    simpa [base] using hh
  obtain ⟨c,_,hc⟩ := isUnit_iff_eq_C_of_isReduced.mp hv
  exact ⟨c,hc⟩

private theorem generates (j : B ≃ₐ[ℂ] Cover f) (S : Subalgebra ℂ B)
    (hf : f ∈ S) (hx : ∀ i, (j (X i)).re ∈ S ∧ (j (X i)).im ∈ S) :
    ∀ x : B, x ∈ S := by
  have h (x : B) : (j x).re ∈ S ∧ (j x).im ∈ S := by
    induction x using MvPolynomial.induction_on with
    | C c =>
      rw [← algebraMap_eq, j.commutes, IsScalarTower.algebraMap_apply ℂ B (Cover f)]
      exact ⟨S.algebraMap_mem c, S.zero_mem⟩
    | add x y h k =>
      rw [map_add]
      exact ⟨S.add_mem h.1 k.1, S.add_mem h.2 k.2⟩
    | mul_X x i h =>
      rw [map_mul, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      obtain ⟨hr,hi⟩ := hx i
      exact ⟨S.add_mem (S.mul_mem h.1 hr) (S.mul_mem (S.mul_mem hf h.2) hi),
        S.add_mem (S.add_mem (S.mul_mem h.1 hi) (S.mul_mem h.2 hr))
          (S.mul_mem (S.mul_mem S.zero_mem h.2) hi)⟩
  intro x
  obtain ⟨w,hw⟩ := j.surjective (base f x)
  have he := (h w).1
  rw [hw] at he
  exact he

/-- Proposition 1 in eigenvector coordinates. -/
theorem reflection (hf : ¬IsUnit f) : HasEigenCoordinates f ↔ IsCoordinate f := by
  refine ⟨?_, eigencoordinates_of_coordinate⟩
  rintro ⟨j,hj⟩
  obtain ⟨i,hi,he⟩ := one_odd_coordinate hf j hj
  let g : B →ₐ[ℂ] B := aeval fun k => if k = i then f else (j (X k)).re
  have hg : g (X i) = f := by simp [g]
  apply (coordinate_iff_generates f).mpr
  refine ⟨g,i,?_,hg⟩
  change ∀ x : B, x ∈ g.range
  apply generates j g.range ⟨X i,hg⟩
  intro k
  by_cases hk : k = i
  · subst k
    obtain ⟨c,hc⟩ := scalar_odd hf j i hi
    constructor
    · have h0 := congrArg QuadraticAlgebra.re (odd_is_multiple hi)
      simp [base,t] at h0
      rw [h0]
      exact g.range.zero_mem
    · rw [hc]
      exact g.range.algebraMap_mem c
  · exact ⟨⟨X k, by simp [g,hk]⟩, by rw [even_im_zero (he k hk)]; exact g.range.zero_mem⟩

end Cover

theorem F_nonunit (e : ℕ) : ¬IsUnit (F e) := by
  intro h
  have hh := h.map (aeval (fun _ : Fin 4 => (0 : ℂ)))
  simp [F, branch] at hh

end Torus
