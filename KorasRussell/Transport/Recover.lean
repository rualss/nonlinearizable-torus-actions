module

public import KorasRussell.Transport.Extension

/-!
# Recovering V on the output side

Only the two equations with the observed coefficients are used in
the iteration. The conductor relation accounts for the linear equation
and the approximate Bézout identity needed for the moving points.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx

variable {k R Q : Type*} [Field k] [CharZero k] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q] [TopologicalSpace R]
    {M : Parameter k R} {p : Patch R}
    {A b bi c ci : R} {S : Subalgebra k R}

theorem output_recover (hM : M.Compatible) (hp : IntegralPatch M p)
    (hA : A ∈ M.ball 1) (hc : c ∈ M.ball 1) (hb : b*bi=1) (hci : c*ci=1) (ha : A*c=b^2)
    (hS : IsClosed (S : Set R)) (hAS : A ∈ S) (hcS : c ∈ S) (hciS : ci ∈ S)
    (huS : (p.target c).x ∈ S) (hzS : p.z ∈ S) (hgS : p.multiplier b bi ∈ S)
    (π : R →ₐ[k] Q) (hπ : Function.Surjective π)
    (hk : ∀ r, π r = 0 → r ∈ S)
    (hE : π (c+p.multiplier b bi*(p.target c).x) = 0)
    (hker : ∀ r, π r = 0 → c+p.multiplier b bi*(p.target c).x ∣ r) :
    p.v ∈ S ∧ GoodPair M (c+p.multiplier b bi*(p.target c).x) (2*c*p.v+(p.target c).x) := by
  let G := p.multiplier b bi
  let U := (p.target c).x
  let r := p.z^2*ci
  let L := A*G
  let B := M.O.map π
  let i := algebraMap k R (2:k)⁻¹
  obtain ⟨n, hn, z, hz, hez⟩ := clear_positive M hc G
  have hcO : c ∈ M.O := (M.ball_zero c).mp (M.ball_mono (by decide : 0 ≤ 1) hc)
  have haO : A ∈ M.O := (M.ball_zero A).mp (M.ball_mono (by decide : 0 ≤ 1) hA)
  have huO : U ∈ M.O := M.O.sub_mem hp.x (M.O.mul_mem hcO hp.v)
  have hi : 2*π i = 1 := by rw [← map_ofNat π 2, ← map_mul, half_eq k R, map_one]
  have hdiv {a : R} (h : a ∈ M.ball 1) : ∃ y ∈ B, π a = π M.t*y := by
    obtain ⟨y,hy,hy'⟩ := h
    exact ⟨π y, ⟨y,hy,rfl⟩, by rw [hy',pow_one,map_mul]⟩
  have he : π c + π G * π U = 0 := by rw [← map_mul, ← map_add]; exact hE
  have hg : π G*π U = -π c := eq_neg_of_add_eq_zero_right he
  have hi' : π c * π ci = 1 := by rw [← map_mul, hci, map_one]
  have hq : π c * π p.v ^ 2 + π U*π p.v + π p.z^2 = 0 := by
    rw [← map_pow, ← map_mul, ← map_mul, ← map_add, ← map_pow, ← map_add]
    exact (congrArg π (p.quadratic c)).trans (map_zero π)
  have hv : π p.v*(π p.v-1)^2 = -(π c*π r)*π p.j := by
    have hc' : c*r = p.z^2 := by rw [show r = _ from rfl, mul_left_comm, hci, mul_one]
    rw [← map_mul π c, hc']
    simpa only [map_mul, map_neg, map_sub, map_pow, map_one] using
      congrArg π p.idempotence_error
  have hm : (π L-π A-π r)^2 = 4*π A*π r := by
    have h : (L-A-r)^2 = 4*A*r := multiplier_square hb hci ha
    simpa only [map_pow, map_mul, map_sub, map_ofNat] using congrArg π h
  have hr : π G * (π p.v^2 + π r) = π p.v := by
    rw [show π r = π p.z ^ 2 * π ci by rw [show r = _ from rfl, map_mul, map_pow]]
    exact multiplier_equation hi' he hq
  have hL : π L = π A*π G := map_mul π A G
  have hLV : π L*(π p.v^2+π r) = π A*π p.v := by rw [hL, mul_assoc, hr]
  have hX : π p.x = π U+π c*π p.v := by
    change π p.x = π (p.x-c*p.v)+_
    rw [map_sub,map_mul,sub_add_cancel]
  have hJ : π p.x*π p.j = (π p.v-1)^2 := by
    rw [← map_mul,p.xj,map_pow,map_sub,map_one]
  have hgi : ∃ a ∈ B, π G*π c^n = π M.t*a :=
    ⟨π z,⟨z,hz,rfl⟩,by rw [← map_pow,← map_mul,hez,map_mul]⟩
  have mem {a : R} (h : a ∈ M.O) : π a ∈ B := ⟨a,h,rfl⟩
  obtain ⟨T,ht,u,e,d,y,hu,he',hd',e₀,d₀,y₀⟩ := output_extension B hn
    (π M.t) (π p.v) (π A) (π c) (π p.x) (π U) (π p.j) (π r) (π L) (π i) (π G) (π ci)
    (mem M.integral) (mem hp.v) (mem haO) (mem hcO) (mem hp.x) (mem huO)
    (mem hp.j) (mem (M.O.algebraMap_mem _)) hi (hdiv hA) (hdiv hc)
    hv hm hLV hg hX hJ hgi hr hL hi'
  let I := G*(1+r)^(2*n)
  let l := G*correction A I r i n*ci
  have hI : I ∈ S := S.mul_mem hgS
    (S.pow_mem (S.add_mem S.one_mem (S.mul_mem (S.pow_mem hzS _) hciS)) _)
  have hw : guess L I ∈ S := S.sub_mem hI (S.mul_mem hAS hgS)
  have hl : l ∈ S := by
    have hr' : r ∈ S := S.mul_mem (S.pow_mem hzS _) hciS
    have hiS : i ∈ S := S.algebraMap_mem _
    unfold l correction
    repeat' first
      | assumption
      | exact S.one_mem
      | exact S.natCast_mem 2
      | apply S.mul_mem
      | apply S.pow_mem
      | apply S.sub_mem
      | apply S.add_mem
  have hd : (d:Q) = π (1-l*(2*c*p.v+U)) := by
    simp only [l, I, correction, map_one, map_mul, map_sub, map_add, map_pow, map_ofNat]
    exact d₀
  refine ⟨?_,goodPair_of_error M π hπ hker T hu hd hd'⟩
  have hq' : π c * π p.v ^ 2 + π U * π p.v + π (p.z^2) = 0 := by rwa [map_pow]
  apply hM.newton π hπ hS hk hq' hcS huS (S.pow_mem hzS 2) hl hw T
    (u := u) (e := e) (d := d) (f := y) hu _ hd _ he' hd'
  · simpa only [guess, I, map_sub, map_mul, map_one, map_add, map_pow] using e₀
  · simp only [l, I, correction, map_one, map_mul, map_sub, map_add, map_pow, map_ofNat]
    exact y₀

end KorasRussell.Stable
