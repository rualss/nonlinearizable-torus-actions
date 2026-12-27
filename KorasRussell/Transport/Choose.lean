module

public import KorasRussell.Transport.Match

/-!
# Simultaneous choice of the two second coefficients

We first clear the finitely many powers of the missing function in the
collision residual. Only then do we choose the correcting coefficients.
This order permits the same exponent to control the later slope.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

open Approx Jet Perturbation Quadric

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

def multiplierK (P : Powers) (t s : R) (n : ℕ) := -(t^P.e)*s^P.m*(s^P.e)^n

theorem multiplierK_mem {L : Subalgebra k R} {t s : R} (ht : t ∈ L) (hs : s ∈ L)
    (P : Powers) (n : ℕ) : multiplierK P t s n ∈ L :=
  L.mul_mem (L.mul_mem (L.neg_mem (L.pow_mem ht _)) (L.pow_mem hs _))
    (L.pow_mem (L.pow_mem hs _) _)

theorem multiplierK_eq {t s : R} (h : t*s=1) (P : Powers) (n : ℕ) :
    multiplierK P t s n * (t^P.e)^n * t^P.m * (s^P.e)^2 = -s^P.e ∧
    multiplierK P t s n * (-(s^P.e)*t^P.m*(t^P.e)^n) = 1 := by
  have hn := powers_unit (powers_unit h P.e) n
  have hm := powers_unit h P.m
  have he := powers_unit h P.e
  unfold multiplierK
  constructor
  · calc
      _ = -((t^P.e * s^P.e)*(t^P.m * s^P.m)*((t^P.e)^n*(s^P.e)^n)*s^P.e) := by ring
      _ = _ := by rw [he,hm,hn]; ring
  · calc
      _ = (t^P.e * s^P.e)*(t^P.m * s^P.m)*((t^P.e)^n*(s^P.e)^n) := by ring
      _ = _ := by rw [he,hm,hn]; ring

variable {M : Parameter k R} {p : Surface R} {L : Subalgebra k R}
    {N : Parameter k L} {q : Patch L}

theorem Submodel.t_mem (H : Submodel M p.patch L N q) : M.t ∈ L := H.t ▸ N.t.property
theorem Submodel.s_mem (H : Submodel M p.patch L N q) : M.s ∈ L := H.s ▸ N.s.property

theorem Submodel.lower_le (H : Submodel M p.patch L N q) :
    lowerAlgebra k p M.t M.s ≤ L := by
  apply Algebra.adjoin_le
  intro a ha
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · exact H.t_mem
  · exact H.s_mem
  · exact H.contains.x
  · exact H.contains.z
  · exact H.contains.v

theorem Submodel.choose_order (H : Submodel M p.patch L N q)
    (P : Powers) {a ζ : R} (ha : a ∈ L) (hζ : ζ ∈ L)
    (hp : Perturbation p (M.t^P.e) (p.y*(M.s^P.e)^2+a) ζ) :
    ∃ n : ℕ, 12 ≤ n ∧ p.z^n *
      Perturbation.residual p (M.t^P.m) (M.t^P.e) (M.s^P.e) (p.y*(M.s^P.e)^2+a) ζ ∈
        lowerAlgebra k p M.t M.s := by
  have hz : p.z ∈ lowerAlgebra k p M.t M.s := Algebra.subset_adjoin (by simp)
  obtain ⟨hy, hL⟩ := H.pole hz
  let U := invertAt (lowerAlgebra k p M.t M.s) p.z hz
  have ht := H.t_mem
  have hs := H.s_mem
  have hx : Contains U p := Contains.with_y (hL H.contains.x) hy (hL H.contains.z)
  have he := residual_mem hx hp hy (U.pow_mem (hL ht) P.m) (U.pow_mem (hL ht) P.e)
    (U.pow_mem (hL hs) P.e) (U.add_mem (U.mul_mem hy (U.pow_mem (U.pow_mem (hL hs) _) _)) (hL ha))
    (hL hζ)
  obtain ⟨m, hm⟩ := he
  refine ⟨12+m, by omega, ?_⟩
  rw [pow_add, mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ hz _) hm

theorem Submodel.interpolate (H : Submodel M p.patch L N q)
    (P : Powers) {a ζ : R} (ha : a ∈ L) (hζ : ζ ∈ L)
    (hp : Perturbation p (M.t^P.e) (p.y*(M.s^P.e)^2+a) ζ) :
    let A := M.t^P.m
    let b := M.t^P.e
    let bi := M.s^P.e
    let S := visible k M.t M.s (p.patch.N A b p.patch.v).x p.x p.z
    ∃ n : ℕ, 12 ≤ n ∧ ∃ c ∈ S, ∃ d ∈ L,
      p.patch.shear b bi - multiplierK P M.t M.s n * p.z^n *
        dot (error p A b bi (p.y*bi^2+a) ζ 0 0) = c+(p.z-b)*(p.z^(n+5)*d) := by
  intro A b bi S
  let U := lowerAlgebra k p M.t M.s
  have ht : M.t ∈ U := Algebra.subset_adjoin (by simp)
  have hs : M.s ∈ U := Algebra.subset_adjoin (by simp)
  have hz : p.z ∈ U := Algebra.subset_adjoin (by simp)
  have hv : p.patch.v ∈ U := Algebra.subset_adjoin (by simp)
  obtain ⟨n,hn,hr⟩ := H.choose_order P ha hζ hp
  obtain ⟨w, hw, he⟩ := remove_collision hp (powers_unit M.ts P.e)
    (multiplierK_eq M.ts P n).1 (U.pow_mem ht _) (U.pow_mem hs _) (U.pow_mem ht _)
    (multiplierK_mem ht hs _ _) hz hv hr
  obtain ⟨r,hR,d,hd,hw'⟩ := finite_interpolation P p M.ts (n+5) hw
  have ht' : M.t ∈ S := Algebra.subset_adjoin (by simp)
  have hs' : M.s ∈ S := Algebra.subset_adjoin (by simp)
  have hz' : p.z ∈ S := Algebra.subset_adjoin (by simp)
  refine ⟨n,hn,-bi+(p.z-b)*r,S.add_mem (S.neg_mem (S.pow_mem hs' _))
    (S.mul_mem (S.sub_mem hz' (S.pow_mem ht' _)) hR),d,H.lower_le hd,?_⟩
  rw [he, hw']
  ring

theorem Submodel.choose_second [CharZero k] (H : Submodel M p.patch L N q)
    (P : Powers) {a ζ : R} (ha : a ∈ L) (hζ : ζ ∈ L)
    (hp : Perturbation p (M.t^P.e) (p.y*(M.s^P.e)^2+a) ζ) :
    let A := M.t^P.m
    let b := M.t^P.e
    let bi := M.s^P.e
    let S := visible k M.t M.s (p.patch.N A b p.patch.v).x p.x p.z
    ∃ n : ℕ, 12 ≤ n ∧ ∃ c ∈ S, ∃ r ∈ L, ∃ s ∈ L,
      c + multiplierK P M.t M.s n * p.z^n *
        dot (error p A b bi (p.y*bi^2+a) ζ r s) = p.patch.shear b bi := by
  intro A b bi S
  obtain ⟨n, hn, c, hc, d, hd, he⟩ := H.interpolate P ha hζ hp
  let i := algebraMap k R (2:k)⁻¹
  let f := -bi*A*b^n
  have hi : i ∈ L := L.algebraMap_mem _
  have hb : b ∈ L := L.pow_mem H.t_mem _
  have hbi : bi ∈ L := L.pow_mem H.s_mem _
  have hf : f ∈ L := L.mul_mem (L.mul_mem (L.neg_mem hbi) (L.pow_mem H.t_mem _)) (L.pow_mem hb _)
  have hw : -i*f*p.patch.v^2*d ∈ L :=
    L.mul_mem (L.mul_mem (L.mul_mem (L.neg_mem hi) hf) (L.pow_mem H.contains.v _)) hd
  obtain ⟨r,hr,s,hs,h⟩ := H.contains.solve (powers_unit M.ts P.e) (half_eq k R) hb hbi hi hw
  exact ⟨n,hn,c,hc,r,hr,s,hs,correct_variation hp (powers_unit M.ts P.e)
    (multiplierK_eq M.ts P n).2 (half_eq k R) n he h⟩

end KorasRussell.Stable
