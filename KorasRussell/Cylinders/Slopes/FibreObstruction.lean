module

public import KorasRussell.Cylinders.Coordinates.CuspLevels
public import KorasRussell.Cylinders.Coordinates.KernelResidue

/-!
# An obstruction from scalar levels on which x stays prime

A polynomial in the normalization parameter of the cusp cannot be the
residue of a function whose general scalar levels keep x prime. Two
points lifting distinct roots would have to belong to the same prime.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear
open KorasRussell.Cylinders.Coordinates

namespace KorasRussell.Cylinders.Slopes

universe u

variable {k A N R : Type u} [Field k] [CharZero k] [IsAlgClosed k]
variable [CommRing A] [Algebra k A] [CommRing N] [IsDomain N] [Algebra k N]
variable [CommRing R] [IsDomain R] [Algebra k R]
variable {ρ : A →ₐ[k] N} {π : A →ₐ[k] R} {x F : A} {l : N} {c : k}

omit [CharZero k] [IsAlgClosed k] [IsDomain N] [IsDomain R] in
private theorem factor_point (hπ : Ordinary π (F-algebraMap k A c)) (hx : ρ x = 0)
    (ε : N →ₐ[k] k) (hc : ε (ρ F) = c) :
    ∃ η : R →ₐ[k] k, η (π x) = 0 ∧ ∀ a, η (π a) = ε (ρ a) := by
  let ψ := ε.comp ρ
  have hh : π.ker ≤ ψ.ker := by
    intro a ha
    obtain ⟨b,rfl⟩ := (hπ.kernel _).mp ha
    change ψ ((F-algebraMap k A c)*b) = 0
    rw [map_mul,map_sub,ψ.commutes,Algebra.algebraMap_self_apply,
      show ψ F = c from hc,sub_self,zero_mul]
  have he := AlgHom.liftOfSurjective_apply π hπ.surjective ψ hh
  exact ⟨_,(he x).trans (by rw [show ψ x = ε (ρ x) from rfl,hx,map_zero]),he⟩

theorem residue_obstruction (hs : Exceptional ρ x l)
    (hp : ∀ a : k, ∃ ε : N →ₐ[k] k, ε l = a)
    {S : Set k} (hS : S.Finite)
    (ho : ∀ c : k, c ∉ S → ∃ π : A →ₐ[k] R, Ordinary π (F-algebraMap k _ c) ∧ Prime (π x))
    (G : k[X]) : ρ F ≠ aeval l G := by
  intro he
  have hc : ∀ c : k, c ∉ S → ∃ π : A →ₐ[k] R, Ordinary π (F-algebraMap k _ c) ∧
      Prime (π x) ∧ π F = algebraMap k R c := by
    intro c h
    obtain ⟨π,hπ,hu⟩ := ho c h
    exact ⟨π,hπ,hu,by rw [← π.commutes,← sub_eq_zero,← map_sub,hπ.kernel]⟩
  have h₀ (b : k) : ¬ x ∣ F-algebraMap k A b := by
    intro hd
    obtain ⟨c,hc'⟩ := (hS.insert b).exists_notMem
    have hu := not_or.mp (mt Set.mem_insert_iff.mpr hc')
    obtain ⟨π,_,hπ,hc''⟩ := hc c hu.2
    have hv := _root_.map_dvd π hd
    rw [map_sub,hc'',π.commutes,← map_sub] at hv
    exact hπ.not_isUnit (isUnit_of_dvd_unit hv
      ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hu.1)).map _))
  have hg := cusp_degree hs he (show F ∈ Algebra.adjoin k {x,F} from
    Algebra.subset_adjoin (by simp)) h₀
  obtain ⟨a,b,hba,hg',_,ha⟩ := choose_pair (P := X)
    (by rw [X_comp]; omega : 0 < (X.comp G).natDegree) hg hS
  rw [X_comp] at ha
  obtain ⟨π,hπ,hq,hc'⟩ := hc _ ha
  obtain ⟨ε,hε⟩ := hp a
  obtain ⟨η,hη⟩ := hp b
  have hx : ρ x = 0 := (hs.kernel _).mpr (dvd_refl _)
  obtain ⟨ε',hε',h₁⟩ := factor_point hπ hx ε
    (by rw [he,← aeval_algHom_apply,hε,coe_aeval_eq_eval])
  obtain ⟨η',hη',h₂⟩ := factor_point hπ hx η
    (by rw [he,← aeval_algHom_apply,hη,coe_aeval_eq_eval,hg'])
  have hh := same_parameter hs he (by omega) π hc' hq (dvd_refl _) ε' η' hε' hη' ε η h₁ h₂
  rw [hε,hη] at hh
  exact hba hh.symm

end KorasRussell.Cylinders.Slopes
