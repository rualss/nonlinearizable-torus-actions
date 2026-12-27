module

public import KorasRussell.Cylinders.Separated.Rotation
public import KorasRussell.Cylinders.Separated.Conjugate

/-!
# Rotation on the cusp coordinates

The rotation preserving x acts by scalars on the two generators of the
cusp after specialization at x=0. One scalar must be nontrivial, since
the rotation changes the class of the free variable in the conormal
module. Restriction to its centre then detects a divisibility.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated.Presentation

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
variable {p q d : ℕ} (M : Presentation k T p q d)
variable {c ζ ε : k}

private theorem compare_z {N : Type u} [CommRing N] [IsDomain N] [IsIntegrallyClosed N]
    {η ξ : T[X] →+* N} (he : η M.x = 0) (hf : ξ M.x = 0)
    {u : N} (hu : IsUnit u) (ht : ξ M.t = η M.t * u) :
    ∃ v, IsUnit v ∧ ξ M.z = η M.z * v := by
  have hz : ξ M.z ^ p = η M.z ^ p * u ^ q := by
    rw [eq_neg_of_add_eq_zero_left (M.cusp_eq hf), eq_neg_of_add_eq_zero_left (M.cusp_eq he),
      ht, mul_pow, neg_mul]
  have ha : Associated (η M.z ^ p) (ξ M.z ^ p) := ⟨(hu.pow q).unit,
    by rw [IsUnit.unit_spec, hz]⟩
  have hd {a b : N} : a^p ∣ b^p ↔ a ∣ b := IsIntegrallyClosed.pow_dvd_pow_iff M.ppos.ne'
  obtain ⟨v,hv⟩ := associated_of_dvd_dvd (hd.mp ha.dvd) (hd.mp ha.symm.dvd)
  exact ⟨v, v.isUnit,hv.symm⟩

private theorem conormal_change (h : X - C (algebraMap k T c) ∈ M.locus) (hζ : ζ ≠ 1)
    (hx : rotate c ζ M.x = M.x) (hz : rotate c ζ M.z - M.z ∈ M.locus^2)
    (ht : rotate c ζ M.t - M.t ∈ M.locus^2) : False := by
  let σ : T[X] →+* T[X] := rotate c ζ
  have hm (r s : T[X]) (hs : s ∈ M.locus) (he : σ s - s ∈ M.locus^2) :
      σ (r*s) - r*s ∈ M.locus^2 := by
    have hu : (σ r - r)*s ∈ M.locus^2 := by
      rw [pow_two]
      exact Ideal.mul_mem_mul (rotate_difference h ζ r) hs
    rw [map_mul, show σ r * σ s - r*s = σ r * (σ s - s) + (σ r - r)*s by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ he) hu
  let L : T[X] := X - C (algebraMap k T c)
  have he : σ L - L ∈ M.locus^2 := by
    obtain ⟨r,s,u,hL⟩ := M.decompose h
    change L = _ at hL
    rw [hL, map_add, map_add, add_sub_add_comm, add_sub_add_comm]
    exact Ideal.add_mem _ (hm r _ M.x_mem (by rw [show σ M.x = M.x from hx, sub_self]
                                              exact Ideal.zero_mem _))
      (Ideal.add_mem _ (hm s _ M.z_mem hz) (hm u _ M.t_mem ht))
  have hs : C (algebraMap k T (ζ-1))*L = σ L - L := by
    dsimp only [L,σ]
    rw [rotate_linear, map_sub, map_one, map_sub, map_one, sub_mul, one_mul]
  rw [← hs] at he
  have hu := ((isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hζ)).map (algebraMap k T)).map C
  have hL : L ∈ M.locus^2 := by
    refine (M.locus^2).mem_of_dvd ?_ he
    rw [← hu.unit_spec]
    exact ⟨↑hu.unit⁻¹, by rw [mul_right_comm, Units.mul_inv, one_mul]⟩
  have hd := square_derivative (translation k T) hL
  change derivative (X-C (algebraMap k T c)) ∈ M.locus at hd
  rw [derivative_X_sub_C] at hd
  exact M.locus_prime.one_notMem hd

private theorem restrict_rotation (hε : ε ^ q = -1) (c ζ : k) {F : T[X]}
    {u : Linear.Space k} (hu : IsUnit u)
    (he : M.cuspMap hε (rotate c ζ F) = M.cuspMap hε F * u) :
    rotate c ζ F - F ∈ M.locus^2 ∨
    M.x.eval (algebraMap k T c) ∣ F.eval (algebraMap k T c) := by
  have hs := M.exceptional hε
  obtain ⟨r,rfl⟩ := hs.units u hu
  have hd : M.x ∣ rotate c ζ F - F * C (algebraMap k T r) := by
    rw [← hs.kernel, map_sub, map_mul, ← Polynomial.algebraMap_apply, AlgHom.commutes,
      he, sub_self]
  by_cases hr : r = 1
  · rw [hr, map_one, map_one, mul_one] at hd
    exact .inl ((M.locus^2).mem_of_dvd hd M.x_square)
  right
  have hv := _root_.map_dvd (evalRingHom (algebraMap k T c)) hd
  rw [coe_evalRingHom, eval_sub, eval_rotate, eval_mul, eval_C,
    ← mul_one_sub, ← map_one (algebraMap k T), ← map_sub] at hv
  exact (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm hr))).map (algebraMap k T)
    |>.dvd_mul_right.mp hv

theorem rotation_divides (h : X - C (algebraMap k T c) ∈ M.locus) (hne : ζ ≠ 0)
    (hζ : ζ ≠ 1) (hx : rotate c ζ M.x = M.x) (hε : ε ^ q = -1) :
    M.x.eval (algebraMap k T c) ∣ M.z.eval (algebraMap k T c) ∨
    M.x.eval (algebraMap k T c) ∣ M.t.eval (algebraMap k T c) := by
  let η := (M.cuspMap hε).toRingHom
  let ξ := η.comp (rotate c ζ)
  have he : η M.x = 0 := ((M.exceptional hε).kernel _).mpr (dvd_refl _)
  have hf : ξ M.x = 0 := by rw [show ξ = η.comp (rotate c ζ) from rfl, RingHom.comp_apply, hx, he]
  have hm : M.locus.map η = M.locus.map ξ := by
    rw [show ξ = η.comp (rotate c ζ) from rfl, ← Ideal.map_map, rotate_ideal h hne]
  have hr : IsLeftRegular (η M.t) := mul_right_injective₀ (M.cusp_t_ne hε)
  obtain ⟨u,hu,ht⟩ := M.compare_t he hf hm hr (M.cusp_dvd hε)
  obtain ⟨v,hv,hz⟩ := M.compare_z he hf hu ht
  rcases M.restrict_rotation hε c ζ (F := M.z) hv hz with hz'|hz'
  · rcases M.restrict_rotation hε c ζ (F := M.t) hu ht with ht'|ht'
    · exact (M.conormal_change h hζ hx hz' ht').elim
    · exact .inr ht'
  · exact .inl hz'

end KorasRussell.Cylinders.Separated.Presentation
