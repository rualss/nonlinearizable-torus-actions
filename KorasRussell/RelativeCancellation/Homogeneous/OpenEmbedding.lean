module

public import KorasRussell.RelativeCancellation.Homogeneous.Weights
public import KorasRussell.RelativeCancellation.Homogeneous.Saturation

/-! Embedding into the marked polynomial chart and clearing its coefficients. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- A polynomial presentation used only on the open part. The scalar
coefficients are required to clear into the marked subalgebra. -/
structure ChartView (k : Type*) [CommRing k] [Algebra k B] (u v s : B)
    (O : Type*) [CommRing O] [Algebra k O] (ι : Type*) where
  embed : B →ₐ[k] MvPolynomial (Option ι) O
  inj : Function.Injective embed
  scalar : ∀ a ∈ base k u v, ∃ d : O, embed a = C d
  clear : ∀ d : O, ∃ (n : ℕ) (a : B), a ∈ base k u v ∧ embed a = embed (u*v)^n * C d
  variable_eq : embed s = X none

theorem pair_mem (u v : B) (p : Model.Plane k) : aeval ![u,v] p ∈ base k u v := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact (base _ _ _).algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact (base _ _ _).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, aeval_X]
    apply (base _ _ _).mul_mem hp
    fin_cases i
    · exact left_mem _ _ _
    · exact right_mem _ _ _

abbrev Ground (k : Type*) [CommRing k] := Model.OpenBase (Polynomial.X : Polynomial k)
abbrev groundMap (k : Type*) [CommRing k] := Model.axisMap (Polynomial.X : Polynomial k)

theorem view_of_maps {ι : Type*} {u v s : B}
    (e : B →ₐ[k] MvPolynomial (Option ι) (Ground k)) (he : Function.Injective e)
    (hu : e u = C (groundMap k (X 0))) (hv : e v = C (groundMap k (X 1)))
    (hs : e s = X none) :
    Nonempty (ChartView k u v s (Ground k) ι) := by
  let β := aeval (R := k) ![u,v]
  have hb (p : Model.Plane k) : e (β p) = C (groundMap k p) := by
    have hh : e.comp β =
        (IsScalarTower.toAlgHom k (Ground k) (MvPolynomial (Option ι) (Ground k))).comp (groundMap k) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply, show β = aeval ![u,v] from rfl, aeval_X]
      fin_cases i
      · exact hu
      · exact hv
    exact DFunLike.congr_fun hh p
  refine ⟨e, he, ?_, ?_, hs⟩
  · intro a ha
    have hr : β.range = base k u v := by
      unfold β base
      rw [aeval_range, Matrix.range_cons_cons_empty]
    obtain ⟨p,rfl⟩ := (hr.symm ▸ ha : a ∈ β.range)
    exact ⟨_,hb p⟩
  · intro d
    let f := Model.denominator (Polynomial.X : Polynomial k)
    obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj f d
    refine ⟨n,β p,pair_mem _ _ _,?_⟩
    have hβ : β f = u*v := by
      unfold f Model.denominator β
      rw [Polynomial.aeval_X, map_mul, aeval_X, aeval_X]
      rfl
    rw [hb, ← hβ, hb, ← map_pow, ← map_mul, mul_comm]
    exact congrArg C hp.symm

section Cylinder

variable {k : Type*} [Field k] (n m r : ℕ)

theorem exists_view (hm : 2 ≤ m) (hr : 2 ≤ r) :
    Nonempty (ChartView k (U k n m) (V k n m r) (S k n m r) (Ground k) (Fin n)) := by
  let F : Polynomial k := Polynomial.X
  let G : Model.Plane k := X 0 ^ (r-1)
  obtain ⟨φ,hU,hV,hS⟩ := Model.pairChart m F G
  let ψ := φ.symm.toAlgHom.comp (Model.tripleMap m F G)
  have he : Model.speed m F G ≠ 0 := by
    intro h
    apply speed_ne_zero k n m r (by omega) (by omega)
    rw [speed, U, V, ← map_mul]
    exact (congrArg (C (σ := Fin n)) ((by
      rw [Model.speed, show F = Polynomial.X from rfl, Polynomial.aeval_X] at h
      exact h) : Model.u k m * Model.v m F G = 0)).trans (map_zero _)
  have hψ : Function.Injective ψ :=
    φ.symm.injective.comp (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors he))
  let θ := optionEquivRight (Ground k) (Fin n)
  let e := (θ.symm.restrictScalars k).toAlgHom.comp (mapAlgHom (σ := Fin n) ψ)
  have hi : Function.Injective e :=
    θ.symm.injective.comp (MvPolynomial.map_injective _ hψ)
  have hb (p : Model.Three k) : θ (e (C p)) = C (ψ p) := by
    change θ (θ.symm (mapAlgHom ψ (C p))) = C (ψ p)
    rw [θ.apply_symm_apply, MvPolynomial.mapAlgHom_apply, map_C]
    rfl
  have hs : S k n m r = C (Model.s m F G) := by
    have h₀ : (X 0 : Model.Three k) * X 0 ^ (r-1) = X 0 ^ r := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    unfold Model.s Model.middle G F
    rw [Polynomial.aeval_X, map_pow, aeval_X, Matrix.cons_val_zero, h₀]
    exact (map_mid C _ _ _ _).symm
  apply view_of_maps e hi
  · apply θ.injective
    rw [U, hb, show θ = optionEquivRight _ _ from rfl, optionEquivRight_C]
    exact congrArg C (φ.symm_apply_eq.mpr hU.symm)
  · apply θ.injective
    rw [V, hb, show θ = optionEquivRight _ _ from rfl, optionEquivRight_C]
    exact congrArg C (φ.symm_apply_eq.mpr hV.symm)
  · apply θ.injective
    rw [hs, hb, show θ = optionEquivRight _ _ from rfl, optionEquivRight_X_none]
    exact congrArg C (φ.symm_apply_eq.mpr hS.symm)

end Cylinder
end KorasRussell.Relative.Homogeneous
