module

public import KorasRussell.Cylinders.Linear.FibreData
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.AlmostIntegral
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Comparing normalizations with a conductor bound

Two presentations of the same fibre in normal Noetherian domains
extend across normalization. One denominator works for all powers
by the conductor bound, so the resulting fractions are almost integral.
The gap at order one then identifies the two marked prime elements
up to a scalar.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open Cylinders.Linear

variable {k A N M : Type*} [Field k] [CommRing A] [CommRing N] [CommRing M]
  [Algebra k A] [Algebra k N] [Algebra k M] [IsDomain N] [IsDomain M]
  {ρ : A →ₐ[k] N} {σ : A →ₐ[k] M} {x : A} {l : N} {r : M}

theorem extend_normalization [IsIntegrallyClosed M] [IsNoetherianRing M]
    (h : Exceptional ρ x l) (g : Exceptional σ x r) :
    ∃ φ : N →ₐ[k] M, ∀ a, φ (ρ a) = σ a := by
  obtain ⟨n,hn⟩ := h.conductor
  choose f hf using hn
  let c := σ (f 1)
  have hc : c ≠ 0 := by
    change σ (f 1) ≠ 0
    rw [Ne,g.kernel,← h.kernel,hf,mul_one]
    exact pow_ne_zero _ h.prime.ne_zero
  have E {a b : A} (he : ρ a = ρ b) : σ a = σ b := by
    rw [← sub_eq_zero,← map_sub,g.kernel,← h.kernel,map_sub,he,sub_self]
  have add (u v : N) : σ (f (u+v)) = σ (f u) + σ (f v) := by
    rw [← map_add]
    exact E (by rw [map_add,hf,hf,hf,mul_add])
  have mul (u v : N) : σ (f (u*v)) * c = σ (f u) * σ (f v) := by
    unfold c
    rw [← map_mul,← map_mul]
    exact E (by rw [map_mul,map_mul,hf,hf,hf,hf]; ring)
  let i := algebraMap M (FractionRing M)
  have hi : Function.Injective i := IsFractionRing.injective _ _
  have hci : i c ≠ 0 := (map_ne_zero_iff i hi).mpr hc
  let ψ (u : N) := i (σ (f u)) / i c
  have he (u : N) (j : ℕ) : i (σ (f (u^j))) = i c * ψ u ^ j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,mul_one]
    | succ j ih =>
      apply mul_right_cancel₀ hci
      rw [pow_succ,← map_mul,mul,map_mul,ih,pow_succ,mul_assoc]
      unfold ψ
      field_simp
  have int (u : N) : IsAlmostIntegral M (ψ u) :=
    ⟨c,mem_nonZeroDivisors_iff_ne_zero.mpr hc,fun j =>
      ⟨σ (f (u^j)),by rw [Algebra.smul_def]; exact he u j⟩⟩
  choose φ hφ using fun u => IsIntegrallyClosed.algebraMap_eq_of_integral (int u).isIntegral
  have H (u : N) : φ u * c = σ (f u) := by
    apply hi
    rw [map_mul,show i (φ u) = ψ u from hφ u,show ψ u = _ from rfl,div_mul_cancel₀ _ hci]
  have ha (a : A) : φ (ρ a) = σ a := by
    apply mul_right_cancel₀ hc
    rw [H,show c = _ from rfl,← map_mul]
    exact E (by rw [hf,map_mul,hf,mul_one,mul_comm])
  have h₀ : φ 0 = 0 := by simpa only [map_zero] using ha 0
  have h₁ : φ 1 = 1 := by simpa only [map_one] using ha 1
  have hsum (u v : N) : φ (u+v) = φ u + φ v := by
    apply mul_right_cancel₀ hc
    rw [H,add,add_mul,H,H]
  have hprod (u v : N) : φ (u*v) = φ u * φ v := by
    apply mul_right_cancel₀ hc
    apply mul_right_cancel₀ hc
    rw [H,mul,← H,← H]
    ring
  exact ⟨{ toFun := φ, map_one' := h₁, map_zero' := h₀,
           map_add' := hsum, map_mul' := hprod, commutes' := fun a => by
             simpa only [AlgHom.commutes] using ha (algebraMap k A a) }, ha⟩

omit [IsDomain M] in
theorem normalization_ext (h : Exceptional ρ x l)
    (φ : N →ₐ[k] N) (he : ∀ a, φ (ρ a) = ρ a) : φ = AlgHom.id k N := by
  obtain ⟨n,hn⟩ := h.conductor
  obtain ⟨b,hb⟩ := hn 1
  rw [mul_one] at hb
  have hl : φ (l^n) = l^n := by rw [← hb,he]
  apply AlgHom.ext
  intro u
  obtain ⟨a,ha⟩ := hn u
  apply mul_left_cancel₀ (pow_ne_zero n h.prime.ne_zero)
  change l^n * φ u = l^n*u
  have H := he a
  rw [ha,map_mul,hl] at H
  exact H

theorem normalization_equiv [IsIntegrallyClosed N] [IsNoetherianRing N]
    [IsIntegrallyClosed M] [IsNoetherianRing M] (h : Exceptional ρ x l) (g : Exceptional σ x r) :
    ∃ φ : N ≃ₐ[k] M, ∀ a, φ (ρ a) = σ a := by
  obtain ⟨φ,hφ⟩ := extend_normalization h g
  obtain ⟨ψ,hψ⟩ := extend_normalization g h
  exact ⟨AlgEquiv.ofAlgHom φ ψ
    (normalization_ext g _ fun a => by rw [AlgHom.comp_apply,hψ,hφ])
    (normalization_ext h _ fun a => by rw [AlgHom.comp_apply,hφ,hψ]),hφ⟩

theorem normalization_scale [IsIntegrallyClosed N] [IsNoetherianRing N]
    [IsIntegrallyClosed M] [IsNoetherianRing M] (h : Exceptional ρ x l) (g : Exceptional σ x r) :
    ∃ (φ : N ≃ₐ[k] M) (c : k), c ≠ 0 ∧ φ l = algebraMap k M c * r ∧ ∀ a, φ (ρ a) = σ a := by
  obtain ⟨φ,hφ⟩ := normalization_equiv h g
  obtain ⟨n,hn⟩ := h.conductor
  obtain ⟨a,ha⟩ := hn (φ.symm r)
  have hv : r ∣ φ l := by
    apply g.prime.dvd_of_dvd_pow (n := n)
    exact g.gap a _ (by rw [← hφ,ha,map_mul,map_pow,AlgEquiv.apply_symm_apply,mul_comm])
  have hp : Prime (φ l) := (MulEquiv.prime_iff φ.toMulEquiv).mpr h.prime
  obtain ⟨u,hu⟩ := g.prime.associated_of_dvd hp hv
  obtain ⟨c,hc⟩ := g.units u u.isUnit
  refine ⟨φ,c,?_,by rw [hc,mul_comm,hu],hφ⟩
  rintro rfl
  rw [map_zero] at hc
  exact u.ne_zero hc.symm

end KorasRussell.Deformations
