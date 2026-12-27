module

public import KorasRussell.Deformations.Special
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # The restriction of an axis-preserving isomorphism to the cusp -/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k : Type*} [Field k] {p q d e m : ℕ} {P Q : Trio k}

abbrev Stabilized (p q d : ℕ) (Q : Trio k) (m : ℕ) :=
  MvPolynomial (Fin m) (Base p q d Q)

theorem scaling [IsAlgClosed k]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 0 < d) (he : 0 < e)
    (E : Stabilized p q e P m ≃ₐ[k] Stabilized p q d Q m)
    (hE : E (C (x p q e P)) = C (x p q d Q)) :
    ∃ c : k, c ≠ 0 ∧
      C (x p q d Q) ∣ E (C (z p q e P)) - algebraMap k _ c ^ q * C (z p q d Q) ∧
      C (x p q d Q) ∣ E (C (t p q e P)) - algebraMap k _ c ^ p * C (t p q d Q) := by
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (by omega : 0 < q)
  have H := extend_exceptional (exceptional P he hε hp hq hc) m
  have G := extend_exceptional (exceptional Q hd hε hp hq hc) m
  have G' := G.change (B := Stabilized p q e P m) E.symm
  rw [← hE,AlgEquiv.symm_apply_apply] at G'
  obtain ⟨φ,c,hc',hφ,h⟩ := normalization_scale H G'
  let ψ := mapAlgHom (σ := Fin m) (special p Q hd hε)
  have eq (a : Stabilized p q e P m) :
      ψ (E a) = φ (mapAlgHom (special p P he hε) a) := (h a).symm
  refine ⟨c,hc',?_,?_⟩
  · rw [← G.kernel]
    change ψ _ = 0
    rw [map_sub,map_mul,map_pow,ψ.commutes,eq]
    simp only [ψ,mapAlgHom_apply,map_C,AlgHom.coe_toRingHom]
    rw [special,lift_z,special,lift_z,map_pow,map_pow,hφ,mul_pow,sub_self]
  · rw [← G.kernel]
    change ψ _ = 0
    rw [map_sub,map_mul,map_pow,ψ.commutes,eq]
    simp only [ψ,mapAlgHom_apply,map_C,AlgHom.coe_toRingHom]
    rw [special,lift_t,special,lift_t,map_mul,map_mul,map_pow,map_pow,hφ,mul_pow]
    have hε' : φ (C (C ε)) = C (C ε) := φ.commutes ε
    rw [hε']
    ring

end KorasRussell.Deformations
