module

public import KorasRussell.Cylinders.Slopes.FibreObstruction
public import KorasRussell.Cylinders.Slopes.PurePole

/-!
# Scalar levels of linear coordinates

The prime x remains prime on general levels by the linear denominator
comparison. This contradicts the cusp obstruction when both coefficients
belong to the Derksen algebra.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear
open KorasRussell.Cylinders.Coordinates

namespace KorasRussell.Cylinders.Slopes

universe u

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
variable {p q d : ℕ}

theorem scalar_fibre (φ : A ≃ₐ[k] MvPolynomial (Fin 4) k) {F : A}
    (hφ : φ F = MvPolynomial.X 0) (c : k) :
    ∃ π : A →ₐ[k] MvPolynomial (Fin 3) k, Ordinary π (F-algebraMap k _ c) := by
  let T := MvPolynomial (Fin 3) k
  let ψ := φ.trans (MvPolynomial.finSuccEquiv k 3)
  have he : ψ F = X := by
    unfold ψ
    rw [AlgEquiv.trans_apply,hφ,MvPolynomial.finSuccEquiv_X_zero]
  let r := algebraMap k T c
  let π := (aeval (R := T) r).restrictScalars k
  have hp : Ordinary π (X - C r) := by
    refine ⟨fun G => ?_,fun t => ⟨C t,aeval_C r t⟩,fun u hu => ?_⟩
    · change aeval r G = 0 ↔ _
      rw [coe_aeval_eq_eval,dvd_iff_isRoot,IsRoot.def]
    · obtain ⟨v,_,hv⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
      exact ⟨v,hv.symm⟩
  have hu := hp.change ψ.symm
  rw [← he,map_sub,ψ.symm_apply_apply,show C r = algebraMap k T[X] c from rfl,ψ.symm.commutes] at hu
  exact ⟨_,hu⟩

theorem general_prime [IsDomain A] [UniqueFactorizationMonoid A] [IsNoetherianRing A]
    {a b x : A} (ha : a ≠ 0) (hx : Prime x)
    (φ : A[X] ≃ₐ[k] MvPolynomial (Fin 4) k)
    (hφ : φ (C b + X*C a) = MvPolynomial.X 0) :
    ∃ S : Set k, S.Finite ∧ ∀ c : k, c ∉ S → ∃ π : A[X] →ₐ[k] MvPolynomial (Fin 3) k,
      Ordinary π ((C b + X*C a)-algebraMap k _ c) ∧ Prime (π (C x)) := by
  obtain ⟨S,hS,hp⟩ := generic_prime (k := k) (N := MvPolynomial (Fin 3) k) ha hx b
  refine ⟨S,hS,fun c hc => ?_⟩
  obtain ⟨π,hπ⟩ := scalar_fibre (A := A[X]) φ hφ c
  exact ⟨π,hπ,hp c hc π (by rw [linear,add_comm (_ * X),mul_comm (C a)]; exact hπ)⟩

theorem divisor_pole [CharZero k] [IsAlgClosed k]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {a b : KR k p q d} (ha : a ≠ 0)
    (φ : source k p q d ≃ₐ[k] MvPolynomial (Fin 4) k)
    (he : φ (C b + X*C a) = MvPolynomial.X 0)
    (hda : KR.x k p q d ∣ a) {t : KR k p q d} (ht : KR.x k p q d ∣ b-t)
    (hb : t ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d}) : False := by
  obtain ⟨hDom,hFac,_,hx'⟩ := PolynomialCover.kr_factoriality k p q d (by omega) hc (by omega)
  have hx := hx' 0
  rw [map_zero,sub_zero] at hx
  obtain ⟨S,hS,hπ⟩ := general_prime ha hx φ he
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < q by omega)
  have hd' : 0 < d := by omega
  have hs := special_fibre hd' hε hp hq hc
  obtain ⟨U,hU⟩ := cusp_polynomial hd' hε hb
  have hbt := (hs.kernel _).mpr ht
  rw [map_sub,sub_eq_zero] at hbt
  have ha₀ := (hs.kernel _).mpr hda
  have hv (r : k) : ∃ η : Space k →ₐ[k] k, η (C (MvPolynomial.X 0)) = r :=
    ⟨aevalTower (MvPolynomial.aeval ![r, (0 : k)]) 0,
      (aevalTower_C _ _ _).trans (MvPolynomial.aeval_X _ _)⟩
  apply residue_obstruction hs.polynomial hv hS hπ U
  rw [map_add,map_mul,coe_mapAlgHom,map_C,map_C,AlgHom.coe_toRingHom,
    ha₀,map_zero,mul_zero,add_zero,hbt,hU]
  exact (aeval_algHom_apply (CAlgHom (R := k) (A := Plane k)) _ _).symm

end KorasRussell.Cylinders.Slopes
