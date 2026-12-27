module

public import KorasRussell.Cylinders.Coordinates.Choice

/-!
# Separating points of the normalization on one level

Suppose a function on the exceptional fibre comes from a nonconstant
polynomial in the normalization parameter. On a scalar level of that
function, any two points in one prime over x have the same normalization
parameter. The conductor lets us test two consecutive high powers.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Coordinates

universe u

variable {k A N R : Type u} [Field k] [IsAlgClosed k]
variable [CommRing A] [Algebra k A] [CommRing N] [Algebra k N]
variable [CommRing R] [Algebra k R]

theorem composition_multiple {G : k[X]} (hG : G ≠ 0) (m : ℕ) :
    ∃ Q : k[X], Q ≠ 0 ∧ G ∣ Q.comp (X^m) := by
  let s := G.roots
  let Q : k[X] := C G.leadingCoeff * (s.map (fun a => X - C (a^m))).prod
  refine ⟨Q, mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hG)) ?_, ?_⟩
  · apply Multiset.prod_ne_zero
    intro hz
    obtain ⟨a,_,he⟩ := Multiset.mem_map.mp hz
    exact X_sub_C_ne_zero _ he
  · unfold Q
    rw [comp_eq_aeval, map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    have hu := Multiset.prod_dvd_prod_of_dvd (S := s)
      (fun a => X - C a) ((aeval (X^m)) ∘ (fun a => X-C (a^m))) (by
        intro a _
        rw [Function.comp_apply, map_sub, aeval_X, aeval_C, dvd_iff_isRoot, IsRoot.def,
          eval_sub, eval_pow, eval_X, Polynomial.algebraMap_eq, eval_C, sub_self])
    have hd := mul_dvd_mul_left (C G.leadingCoeff) hu
    change C G.leadingCoeff * (G.roots.map (fun a => X-C a)).prod ∣ _ at hd
    rw [← (IsAlgClosed.splits G).eq_prod_roots] at hd
    exact hd

variable {ρ : A →ₐ[k] N} {x f w : A} {l : N} {G : k[X]} {c : k}

theorem scalar_over_level (hs : Exceptional ρ x l) (hf : ρ f = aeval l G)
    (hG : 0 < G.natDegree) {M : ℕ} (hc : ∀ a, ∃ t, ρ t = l^M*a) {m : ℕ} (hm : M ≤ m)
    (hw : ρ w = l^m) [IsDomain R] (π : A →ₐ[k] R)
    (hx : π x = 0) (hp : π f = algebraMap k R c) : ∃ a : k, algebraMap k R a = π w := by
  have hh : G-C c ≠ 0 :=
    ne_zero_of_natDegree_gt (show 0 < (G-C c).natDegree by rwa [natDegree_sub_C])
  obtain ⟨Q,hQ,H,hH⟩ := composition_multiple hh m
  have he : aeval (l^m) Q = ρ (f-algebraMap k A c) * aeval l H := by
    have h := congrArg (aeval l) hH
    rw [aeval_comp, map_pow, aeval_X, map_mul, map_sub, aeval_C] at h
    rw [map_sub, hf, ρ.commutes, h]
  obtain ⟨v,hv⟩ := hc (l^(m-M)*aeval l H)
  have hd : x ∣ w*aeval w Q - (f-algebraMap k A c)*v := by
    rw [← hs.kernel, map_sub, map_mul, ← aeval_algHom_apply, hw, he, map_mul, hv, ← mul_assoc
      (l^M), ← pow_add, Nat.add_sub_of_le hm, mul_left_comm, sub_self]
  have hz : π (w*aeval w Q - (f-algebraMap k A c)*v) = 0 :=
    zero_dvd_iff.mp (hx ▸ _root_.map_dvd π hd)
  rw [map_sub, map_mul, ← aeval_algHom_apply, map_mul, map_sub, π.commutes,
    hp, sub_self, zero_mul, sub_zero] at hz
  exact scalar_of_algebraic (show IsAlgebraic k (π w) from
    ⟨X*Q,mul_ne_zero X_ne_zero hQ,by rw [map_mul,aeval_X,hz]⟩)

theorem same_parameter [IsDomain R]
    (hs : Exceptional ρ x l) (hf : ρ f = aeval l G) (hG : 0 < G.natDegree)
    (π : A →ₐ[k] R) (hp : π f = algebraMap k R c)
    {q : R} (hq : Prime q) (hqx : q ∣ π x)
    (ε η : R →ₐ[k] k) (hε : ε q = 0) (hη : η q = 0)
    (ε' η' : N →ₐ[k] k)
    (he : ∀ a, ε (π a) = ε' (ρ a)) (he' : ∀ a, η (π a) = η' (ρ a)) :
    ε' l = η' l := by
  obtain ⟨M,hc⟩ := hs.conductor
  have hh (m : ℕ) (hm : M ≤ m) : (ε' l)^m = (η' l)^m := by
    obtain ⟨w,hw⟩ := hc (l^(m-M))
    rw [← pow_add,Nat.add_sub_of_le hm] at hw
    let ψ := reduceAt k q
    have := surface_domain hq
    have hx : (ψ.comp π) x = 0 := (reduceAt_zero (k := k)).mpr hqx
    have hp' : (ψ.comp π) f = algebraMap k _ c := by rw [AlgHom.comp_apply,hp,ψ.commutes]
    obtain ⟨a,ha⟩ := scalar_over_level hs hf hG hc hm hw (ψ.comp π) hx hp'
    have hd : q ∣ π w - algebraMap k R a := by
      rw [← reduceAt_zero (k := k), map_sub, AlgHom.commutes, sub_eq_zero]
      exact ha.symm
    have hold (θ : R →ₐ[k] k) (ht : θ q = 0) : θ (π w) = a := by
      have hh := zero_dvd_iff.mp (ht ▸ _root_.map_dvd θ hd)
      rwa [map_sub, θ.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hh
    have hh := (hold ε hε).trans (hold η hη).symm
    rwa [he,he',hw,map_pow,map_pow] at hh
  by_cases h : ε' l = 0
  · have hu := hh (M+1) (by omega)
    rw [h,zero_pow (by omega),eq_comm,pow_eq_zero_iff (by omega)] at hu
    exact h.trans hu.symm
  have hu := hh (M+1) (by omega)
  rw [pow_succ,pow_succ,← hh M le_rfl] at hu
  exact mul_left_cancel₀ (pow_ne_zero _ h) hu

end KorasRussell.Cylinders.Coordinates
