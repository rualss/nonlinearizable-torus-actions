module

public import Mathlib.RingTheory.Finiteness.Prod
public import ComplexityTwo.Lattice
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
An alternative splitting for the lattice of §12.
No domain, Noetherian or separatedness assumption. Take m = 2c.
Maps compose in function order: L(T(v)) corresponds to v T L in row notation.
-/
@[expose] public section

namespace ComplexityTwo.FiniteSplit
open Gluing ComplexityTwo.Lattice
noncomputable section

variable {A : Type*} [CommRing A] {n m : ℕ} {x : A}
abbrev W (A : Type*) (n : ℕ) := Fin n → A
abbrev Op (A : Type*) [CommRing A] (n : ℕ) := W A n →ₗ[A] W A n

def scale (x : A) (m n : ℕ) : Op A n := x^m • LinearMap.id
def N (x : A) (m : ℕ) (T : Op A n) := (scale x m n).range.comap T

theorem scale_inj (hx : IsLeftRegular x) (m n : ℕ) :
    Function.Injective (scale x m n) := by
  intro u v h
  exact funext (fun j => (hx.pow m) (congrFun h j))

theorem reflect {v : W A n} {u : V x n} (h : extend x n v = x^m • u) :
    v ∈ (scale x m n).range := by
  have hd (j) : x^m ∣ v j := by
    have hh := congrFun h j
    change algebraMap A (Hat x) (v j) = x^m • u j at hh
    rw [Algebra.smul_def,map_pow] at hh
    exact (modPow_inj_iff _ _ m).mp (completion_reflects x m) _ ⟨u j,hh⟩
  choose w hw using hd
  exact ⟨w,funext (fun j => (hw j).symm)⟩

def ApproxOp (x : A) (m : ℕ) (T : Op A n) (K : Lattice.End x n) :=
  ∀ v, ∃ u, K (extend x n v) - extend x n (T v) = x^(m+m) • u

theorem approximation (K : Lattice.End x n) (m : ℕ) :
    ∃ T : Op A n, ApproxOp x m T K := by
  let B := Pi.basisFun A (Fin n)
  choose t u hu using (fun j => density x n (K (extend x n (B j))) (m+m))
  let T := B.constr A t
  let U := B.constr A u
  have h : K.comp (extend x n) - (extend x n).comp T = x^(m+m) • U := by
    apply B.ext
    intro j
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, T,U,
      Module.Basis.constr_basis, hu]
  refine ⟨T,fun v => ⟨U v,?_⟩⟩
  exact LinearMap.congr_fun h v

theorem product_error (hx : IsLeftRegular x) (K H : Lattice.End x n)
    (hKH : ∀ a, H (K a) = x^m • a)
    {T L : Op A n} (hT : ApproxOp x m T K) (hL : ApproxOp x m L H) :
    ∃ Q : Op A n, ∀ v, x^(m+m) • Q v = x^m • v - L (T v) := by
  let D := scale x m n - L.comp T
  have hr (v : W A n) : D v ∈ (scale x (m+m) n).range := by
    obtain ⟨u,hu⟩ := hT v
    obtain ⟨w,hw⟩ := hL (T v)
    apply reflect (u:=H u+w)
    change extend x n (x^m • v-L (T v)) = _
    rw [map_sub,map_smul,← hKH,smul_add,← map_smul,← hu,← hw,map_sub,sub_add_sub_cancel]
  exact Projective.pullback (scale x (m+m) n) D (scale_inj hx _ _) hr

/-- The submodule defined by finite congruences is the actual lattice. -/
theorem finite_description (hx : IsLeftRegular x) (K H : Lattice.End x n)
    (hKH : ∀ a, H (K a) = x^m • a) (hHK : ∀ a, K (H a) = x^m • a)
    {T : Op A n} (hT : ApproxOp x m T K) :
    N x m T = lattice H := by
  ext v
  obtain ⟨u,hu⟩ := hT v
  rw [pow_add,mul_smul] at hu
  constructor
  · rintro ⟨b,hb⟩
    change x^m • b = T v at hb
    rw [← hb,map_smul] at hu
    have he := sub_eq_iff_eq_add.mp hu
    rw [← smul_add] at he
    refine ⟨x^m • u + extend x n b,?_⟩
    apply cancel_hat hx m
    rw [← map_smul,← he,hKH]
  · rintro ⟨b,hb⟩
    rw [← hb,hHK] at hu
    apply reflect (u:=b-x^m • u)
    rw [smul_sub,← hu,sub_sub_cancel]

/-- Explicit splitting maps with π ∘ ι = id. -/
theorem split (hx : IsLeftRegular x) (T L Q Q' : Op A n)
    (hQ : ∀ v, x^(m+m) • Q v = x^m • v - L (T v))
    (hQ' : ∀ v, x^(m+m) • Q' v = x^m • v - T (L v)) :
    let M := N x m T
    ∃ (ι : M →ₗ[A] (W A n × W A n)) (π : (W A n × W A n) →ₗ[A] M),
      (∀ a b, (π (a,b)).val = L a + x^m • b) ∧
      (∀ v, x^m • (ι v).1 = T v.val ∧ (ι v).2 = Q v.val) ∧
      π.comp ι = LinearMap.id := by
  intro M
  obtain ⟨J,hJ⟩ := Projective.pullback (scale x m n) (T.comp M.subtype)
    (scale_inj hx _ _) (fun v => v.property)
  let ι := J.prod (Q.comp M.subtype)
  let F := L.coprod (scale x m n)
  have he (v : W A n × W A n) : F v ∈ M := by
    obtain ⟨a,b⟩ := v
    refine ⟨a-x^m • Q' a+T b,?_⟩
    change x^m • (a - x^m • Q' a + T b) = T (L a + x^m • b)
    rw [smul_add,smul_sub,← mul_smul,← pow_add,hQ',sub_sub_cancel,map_add,map_smul]
  let π := LinearMap.codRestrict M F he
  refine ⟨ι,π,fun _ _ => rfl,fun v => ⟨hJ v,rfl⟩,?_⟩
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change L (J v) + x^m • Q v.val = v.val
  have hj : x^m • J v = T v.val := hJ v
  apply scale_inj hx m n
  change x^m • (L (J v) + x^m • Q v.val) = x^m • v.val
  rw [smul_add,← map_smul,hj,← mul_smul,← pow_add,hQ,add_sub_cancel]

/-- The explicit finite construction implies projectivity for general rings. -/
theorem projective (hx : IsLeftRegular x) (K H : Lattice.End x n) (m : ℕ)
    (hKH : ∀ a, H (K a) = x^m • a) (hHK : ∀ a, K (H a) = x^m • a) :
    (lattice H).FG ∧ Module.Projective A (lattice H) := by
  obtain ⟨T,hT⟩ := approximation K m
  obtain ⟨L,hL⟩ := approximation H m
  obtain ⟨Q,hQ⟩ := product_error hx K H hKH hT hL
  obtain ⟨Q',hQ'⟩ := product_error hx H K hHK hL hT
  obtain ⟨ι,π,_,_,hp⟩ := split hx T L Q Q' hQ hQ'
  rw [← finite_description hx K H hKH hHK hT]
  refine ⟨Module.Finite.iff_fg.mp (Module.Finite.of_surjective π ?_),
    Module.Projective.of_split ι π hp⟩
  exact fun v => ⟨ι v, LinearMap.congr_fun hp v⟩

section BasisCertificate

variable {M F E : Type*} [AddCommGroup M] [Module A M]
    [AddCommGroup F] [Module A F] [AddCommGroup E] [Module A E]

theorem idempotent (ι : M →ₗ[A] F) (π : F →ₗ[A] M)
    (h : π.comp ι = LinearMap.id) :
    (ι.comp π).comp (ι.comp π) = ι.comp π := by
  rw [LinearMap.comp_assoc,← LinearMap.comp_assoc  _ ι π,h,LinearMap.id_comp]

/-- A pair of checked rectangular matrices suffices to supply a basis. -/
def basisEquiv (ι : M →ₗ[A] F) (π : F →ₗ[A] M)
    (h : π.comp ι = LinearMap.id) (P : E →ₗ[A] F) (Q : F →ₗ[A] E)
    (hPQ : P.comp Q = ι.comp π) (hQP : Q.comp P = LinearMap.id) : E ≃ₗ[A] M :=
  LinearEquiv.ofLinearMap (π.comp P) (Q.comp ι) (by
    rw [LinearMap.comp_assoc,← LinearMap.comp_assoc _ Q P,hPQ,
      LinearMap.comp_assoc, h, LinearMap.comp_id,h]) (by
    rw [LinearMap.comp_assoc,← LinearMap.comp_assoc _ π ι,← hPQ,
      LinearMap.comp_assoc,hQP,LinearMap.comp_id,hQP])

def matrixBasis {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (ι : M →ₗ[A] (ι₀ → A)) (π : (ι₀ → A) →ₗ[A] M)
    (h : π.comp ι = LinearMap.id)
    (P : Matrix ι₀ (Fin n) A) (Q : Matrix (Fin n) ι₀ A)
    (hPQ : Matrix.mulVecLin (P*Q) = ι.comp π) (hQP : Q*P=1) :
    Module.Basis (Fin n) A M :=
  (Pi.basisFun A (Fin n)).map
    (basisEquiv ι π h (Matrix.mulVecLin P) (Matrix.mulVecLin Q)
      (by rw [← Matrix.mulVecLin_mul,hPQ])
      (by rw [← Matrix.mulVecLin_mul,hQP,Matrix.mulVecLin_one]))

theorem basis_iff {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    (ι : M →ₗ[A] (ι₀ → A)) (π : (ι₀ → A) →ₗ[A] M)
    (h : π.comp ι = LinearMap.id) (n : ℕ) :
    Nonempty (Module.Basis (Fin n) A M) ↔
      ∃ (P : Matrix ι₀ (Fin n) A) (Q : Matrix (Fin n) ι₀ A),
        Matrix.mulVecLin (P*Q) = ι.comp π ∧ Q*P = 1 := by
  constructor
  · rintro ⟨B⟩
    let e := B.equivFun
    obtain ⟨P,hP⟩ := Matrix.toLin'.surjective (ι.comp e.symm.toLinearMap)
    obtain ⟨Q,hQ⟩ := Matrix.toLin'.surjective (e.toLinearMap.comp π)
    change Matrix.mulVecLin P = _ at hP
    change Matrix.mulVecLin Q = _ at hQ
    refine ⟨P,Q,?_,?_⟩
    · rw [Matrix.mulVecLin_mul,hP,hQ,LinearMap.comp_assoc,
        ← LinearMap.comp_assoc _ _ e.symm.toLinearMap, e.symm_comp,LinearMap.id_comp]
    · apply Matrix.mulVecLin_injective
      rw [Matrix.mulVecLin_mul,hP,hQ,LinearMap.comp_assoc,
        ← LinearMap.comp_assoc _ _ π,h,LinearMap.id_comp,e.comp_symm,Matrix.mulVecLin_one]
  · rintro ⟨P,Q,hP,hQ⟩
    exact ⟨matrixBasis ι π h P Q hP hQ⟩

end BasisCertificate
end
end ComplexityTwo.FiniteSplit
