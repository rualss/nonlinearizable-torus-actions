module

public import KorasRussell.Transport.InputEstimates

/-!
# Density from the input matrix and Z

The conclusion is density with respect to the topology defined by the
smaller integral subalgebra. In particular no expression involving the
missing coordinate y enters the recovery argument.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx

variable {k R Q : Type*} [Field k] [CharZero k] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q]

theorem half_eq (k : Type*) [Field k] [CharZero k] (R : Type*) [CommRing R] [Algebra k R] :
    2 * algebraMap k R (2:k)⁻¹ = 1 := by
  simpa only [map_mul, map_one, map_ofNat] using
    congrArg (algebraMap k R) (mul_inv_cancel₀ (two_ne_zero (α := k)))

theorem third_eq (k : Type*) [Field k] [CharZero k] (R : Type*) [CommRing R] [Algebra k R] :
    3 * algebraMap k R (3:k)⁻¹ = 1 := by
  have hn : (3:k) ≠ 0 := by norm_num
  simpa only [map_mul, map_one, map_ofNat] using congrArg (algebraMap k R) (mul_inv_cancel₀ hn)

variable [TopologicalSpace R] {M : Parameter k R} {p : Patch R}
  {A b bi : R} {S : Subalgebra k R}

theorem input_recover (hM : M.Compatible) (hp : IntegralPatch M p)
    (hA : A ∈ M.ball 1) (hb : b ∈ M.ball 1) (hbi : b*bi=1)
    (hS : IsClosed (S : Set R)) (hAS : A ∈ S) (hiS : bi ∈ S) (hzS : p.z ∈ S)
    (π : R →ₐ[k] Q) (hπ : Function.Surjective π) (hk : ∀ r, π r = 0 → r ∈ S)
    (he : π ((p.N A b 1).d-b) = 0) : p.v ∈ S := by
  let B := M.O.map π
  obtain ⟨a, ha, eA⟩ := hA
  obtain ⟨b₀, hb₀, eb⟩ := hb
  rw [pow_one] at eA eb
  let w := p.z*bi
  let i := algebraMap k R (2:k)⁻¹
  let j := algebraMap k R (3:k)⁻¹
  have hz : π p.z = π M.t*π b₀ * π w := by
    rw [← map_mul, ← eb, ← map_mul]
    unfold w
    rw [mul_left_comm, hbi, mul_one]
  have hi : π i ∈ B := ⟨_, M.O.algebraMap_mem _, rfl⟩
  have hj : π j ∈ B := ⟨_, M.O.algebraMap_mem _, rfl⟩
  have hi' : 2*π i=1 := by rw [← map_ofNat π 2, ← map_mul, half_eq k R, map_one]
  have hj' : 3*π j=1 := by rw [← map_ofNat π 3, ← map_mul, third_eq k R, map_one]
  have hv : π p.v ∈ B := ⟨_, hp.v, rfl⟩
  have hh : π p.h ∈ B := ⟨_, hp.h, rfl⟩
  have ht : π M.t ∈ B := ⟨_, M.integral,rfl⟩
  have ha' : π a ∈ B := ⟨_,ha,rfl⟩
  have hb' : π b₀ ∈ B := ⟨_,hb₀,rfl⟩
  have hei : π b * π bi = 1 := by rw [← map_mul, hbi, map_one]
  have hq : ((p.map π.toRingHom).N (π A) (π b) 1).d - π b = 0 := by
    rw [map_sub] at he
    have hh := congrArg Quadric.Frame.d (p.map_N π.toRingHom A b 1)
    change π (p.N A b 1).d = ((p.map π.toRingHom).N (π A) (π b) (π 1)).d at hh
    rwa [hh, map_one] at he
  obtain ⟨h₁,h₂⟩ := (p.map π.toRingHom).mod_input hei (isUnit_iff_dvd_one.mpr ⟨_,hi'.symm⟩) hq
  change (1+π A)*(π p.z*π bi) = 2*π p.v + π b*π p.h at h₁
  rw [← map_mul π p.z, eA, eb, map_mul π M.t a, map_mul π M.t b₀] at h₁
  have hw : π w ∈ B := by
    obtain ⟨N,hN⟩ := M.clear w
    apply cancel_integral B ht ha' _ N
    · exact ⟨_,hN, by rw [map_mul, map_pow]; rfl⟩
    · rw [show (1+π M.t*π a)*π w = _ from h₁]
      exact B.add_mem (B.mul_mem (B.natCast_mem 2) hv) (B.mul_mem (B.mul_mem ht hb') hh)
  have heq : π M.t * π b₀ * π w * π p.h = π p.v*(1-π p.v) := by
    rw [← hz, ← map_mul, p.zh, map_mul, map_sub, map_one]
  obtain ⟨h₃, h₄⟩ := input_errors B hv hw hh ha' hb' hi hj hi' hj' h₁ heq
  have hwS : w ∈ S := S.mul_mem hzS hiS
  have hl : -1+w*j ∈ S := S.add_mem (S.neg_mem S.one_mem) (S.mul_mem hwS (S.algebraMap_mem _))
  apply newton_base hM π hπ hS hk (a := 1) (b := -(1+2*w)) (c := (1+A)*w^2)
    (l := -1+w*j) (w := w*i) _ S.one_mem
    (S.neg_mem (S.add_mem S.one_mem (S.mul_mem (S.natCast_mem 2) hwS)))
    (S.mul_mem (S.add_mem S.one_mem hAS) (S.pow_mem hwS _))
    hl (S.mul_mem hwS (S.algebraMap_mem _))
  · simpa only [map_sub, map_mul] using h₃
  · simpa only [map_sub, map_one, map_mul, map_neg, map_add, map_ofNat] using h₄
  · rw [one_mul, map_add, map_neg, map_one, map_mul]
    exact B.add_mem (B.neg_mem B.one_mem) (B.mul_mem hw hj)
  · change (π p.v)^2 - (1+2*(π p.z*π bi))*π p.v + (1+π A)*(π p.z*π bi)^2 = 0 at h₂
    simpa only [w, map_mul, map_add, map_neg, map_pow, map_one, map_ofNat, one_mul, neg_mul,
      sub_eq_add_neg] using h₂

/-- The input density assertion over an arbitrary coefficient field
of characteristic zero. -/
theorem input_density (hM : M.Compatible) (hp : IntegralPatch M p)
    (hA : A ∈ M.ball 1) (hb : b ∈ M.ball 1) (hbi : b*bi=1)
    (hS : IsClosed (S : Set R)) (ht : M.t ∈ S) (hs : M.s ∈ S)
    (hAS : A ∈ S) (hbS : b ∈ S) (hiS : bi ∈ S)
    (hd : (p.N A b 1).d ∈ S) (ha : (p.N A b 1).x ∈ S) (hv : (p.N A b 1).v ∈ S)
    (hz : p.z ∈ S) : ∀ r : R, r ∈ S := by
  let E := (p.N A b 1).d-b
  let π := Ideal.Quotient.mkₐ k (Ideal.span {E})
  obtain ⟨h₁, -, h₂⟩ := p.initial_eqs A b
  have he : E*p.x ∈ S := by
    rw [show E*p.x = _ from h₁]
    exact S.mul_mem (S.add_mem ha (S.pow_mem hbS _)) hz
  have hcon : ∀ r : R, E*r ∈ S := by
    apply quadratic_conductor _ (hM.cancel_one_add hS hAS hA) _ _ h₂ (S.sub_mem hd hbS) he
    · intro U hU hX
      exact input_generate hp hbi (hU ht) (hU hs) (hU hAS) (hU hbS) (hU hiS)
        (hU hd) (hU ha) (hU hv) (hU hz) hX
    · exact S.sub_mem (S.mul_mem (S.mul_mem (S.natCast_mem 2) hbS) hz) ha
    · exact S.mul_mem (S.pow_mem hbS _) (S.pow_mem hz _)
  have hker (r : R) (h : π r = 0) : r ∈ S := by
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    exact hcon a
  have hV := input_recover hM hp hA hb hbi hS hAS hiS hz π
    (Ideal.Quotient.mkₐ_surjective _ _) hker (Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _)))
  refine input_generate hp hbi ht hs hAS hbS hiS hd ha hv hz ?_
  apply hM.cancel_one_add hS hAS hA
  have H : (1+A)*p.x = (p.N A b 1).x - 2*b*p.z + b^2*p.v := by
    simp only [Patch.N]
    ring
  rw [H]
  exact S.add_mem (S.sub_mem ha (S.mul_mem (S.mul_mem (S.natCast_mem 2) hbS) hz))
    (S.mul_mem (S.pow_mem hbS _) hV)

end KorasRussell.Stable
