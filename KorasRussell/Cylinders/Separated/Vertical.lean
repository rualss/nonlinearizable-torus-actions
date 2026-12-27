module

public import KorasRussell.Cylinders.Separated.Conormal
public import KorasRussell.Cylinders.Separated.Conjugate
public import KorasRussell.Cylinders.Separated.ParameterObstruction

/-!
# Exclusion when the singular plane is extended

On the finite correspondence over the normalization of the special
fibre the two images of t are associated. The resulting equality of
powers descends both generators of the cusp via their nonzero traces.
The degree and surface obstructions then apply.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

theorem regular_left {T N : Type*} [CommRing T] [Nontrivial T] [CommRing N] [IsDomain N]
    {ρ : T[X] →+* N} {P F : T[X]} (hm : P.Monic) (hp : 0 < P.natDegree) (hf : ρ F ≠ 0) :
    IsLeftRegular (left ρ P F) := by
  have : Module.Free N (PairRing ρ P) :=
    (relation_monic hm hp (ρ.comp C) (ρ P)).free_adjoinRoot
  have hu : IsSMulRegular (PairRing ρ P) (ρ F) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := PairRing ρ P)
      (mem_nonZeroDivisors_of_ne_zero hf)
  intro x y he
  apply hu
  exact (Algebra.smul_def (ρ F) x).trans (he.trans (Algebra.smul_def (ρ F) y).symm)

namespace Presentation

universe u

variable {k T : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing T] [Algebra k T]
variable {p q d : ℕ} (M : Presentation k T p q d)
variable {a b : T} {P : T[X]} {ε : k}

private theorem descend [Nontrivial T] {N : Type u} [CommRing N] [IsDomain N] [Algebra k N]
    {ρ : T[X] →ₐ[k] N} {l : N} (hs : Exceptional ρ M.x l)
    (hr : ρ M.t ≠ 0) (hd' : ρ M.t ∣ ρ M.z)
    (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    ParamImage ρ P (ρ M.t) ∧ ParamImage ρ P (ρ M.z) := by
  let η := left ρ.toRingHom P
  let ξ := right ρ.toRingHom P
  have hm' : M.locus.map η = M.locus.map ξ := by
    have hc : η.comp C = ξ.comp C := RingHom.ext (fun a => (right_C ρ.toRingHom P a).symm)
    rw [← h, Ideal.map_map, Ideal.map_map, hc]
  have hx' : InParameter P M.x := hx.symm ▸ fixed_input P a b
  have hη : η M.x = 0 := by
    have hz : ρ.toRingHom M.x = 0 := (hs.kernel _).mpr (dvd_refl _)
    rw [show η = left ρ.toRingHom P from rfl, left_apply, hz, map_zero]
  have hξ : ξ M.x = 0 := (fixed_parameter ρ.toRingHom hx').trans hη
  have ht : IsLeftRegular (η M.t) := regular_left (ρ := ρ.toRingHom) (F := M.t) hm hp hr
  have hd : η M.t ∣ η M.z := _root_.map_dvd (AdjoinRoot.of (relation P (ρ.toRingHom.comp C) (ρ P))) hd'
  obtain ⟨u,hu,he⟩ := M.compare_t hη hξ hm' ht hd
  have he' : ξ M.t ^ P.natDegree = η M.t ^ P.natDegree :=
    fixed_power_of_unit (ρ := ρ) (F := M.t) hm hp hx' hs.kernel hs.units hu he
  have hz : ParamImage ρ P (ρ M.z) := power_to_parameter (ρ := ρ) hm hp hs.kernel M.x_square
    M.z_nonzero (M.z_coefficients hm hp hx h) (Nat.mul_pos M.ppos hp) (M.compare_power hη hξ he')
  have ht' : ParamImage ρ P (ρ M.t) := power_to_parameter (ρ := ρ) hm hp hs.kernel
    (M.square_firstLine M.x_square) M.t_nonzero (M.t_coefficients hm hp hx h) hp he'
  exact ⟨ht',hz⟩

theorem not_vertical (hm : P.Monic) (hp : 0 < P.natDegree) (hP : P.eval 0 = 0)
    (ha : a ≠ 0) (hx : M.x = form a b P) : (M.locus.comap C).map C ≠ M.locus := by
  intro h
  obtain ⟨hDom,hFac,_,_⟩ := M.coefficients
  have := finite_coefficients M.change
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) M.qpos
  obtain ⟨ht',hz⟩ := M.descend (M.exceptional hε) (M.cusp_t_ne hε) (M.cusp_dvd hε) hm hp hx h
  have ht := (ParamImage.scalar (M.cuspMap hε) P ε⁻¹).mul ht'
  rw [M.cusp_z hε] at hz
  rw [M.cusp_t hε, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (M.epsilon_ne hε), map_one,
    one_mul] at ht
  have hdeg : 0 < M.x.natDegree := by rw [hx, degree_form ha]; exact hp
  have hs := M.exceptional hε
  have ho : HasFibres k (Space k) M.x := ordinary_all M.change
  have hdet : Detects k M.x := detection M.hp M.hq M.hc M.hd M.change hdeg
  obtain ⟨D,hn,hne,hfix⟩ := invariant_translation M.qpos M.dpos M.change
  change D M.x = 0 at hfix
  rw [hx] at hs ho hdet hfix
  exact excluded_parameter M.hp M.hq M.hc hm hp hP ha hs ho hdet
    (coefficient_trdeg M.ppos M.change) hn hne hfix ht hz

end Presentation
end KorasRussell.Cylinders.Separated
