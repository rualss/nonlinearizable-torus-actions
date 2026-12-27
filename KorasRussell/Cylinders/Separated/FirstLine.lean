module

public import KorasRussell.Cylinders.Separated.TransverseJet
public import KorasRussell.Cylinders.Separated.Shift
public import KorasRussell.Cylinders.Separated.Form

/-!
# The first transverse line

For a vertical singular plane and x = aP(w)+b with P monic,
differentiation shows that the slope vanishes on the finite thickening
x=z=0. Translating the equation there forces the first transverse line
to be invariant.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated.Presentation

universe u

variable {k T : Type u} [Field k] [CharZero k] [CommRing T] [Algebra k T]
variable {p q d : ℕ} (M : Presentation k T p q d)

omit [CharZero k] in
theorem decompose {a : T[X]} (ha : a ∈ M.locus) :
    ∃ r s u, a = r*M.x + (s*M.z + u*M.t) := by
  obtain ⟨r,v,hv,he⟩ := Ideal.mem_span_insert.mp ha
  obtain ⟨s,u,rfl⟩ := Ideal.mem_span_pair.mp hv
  exact ⟨r,s,u,he⟩

omit [CharZero k] in
theorem plane_stable (h : (M.locus.comap C).map C = M.locus) :
    Stable (translation k T) M.locus := stable_of_extended h

omit [CharZero k] in
private theorem jet_derivative (h : (M.locus.comap C).map C = M.locus) :
    M.jet (derivative M.x) = 0 := by
  have ht : derivative M.t ∈ M.locus := M.plane_stable h _ M.t_mem
  obtain ⟨v,hv⟩ := M.jet_divides ht
  have h₀ : (Jet.variableT k[X][X] q)^(q-1) * M.jet (derivative M.t) = 0 := by
    rw [hv, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel M.qpos, Jet.T_pow, zero_mul]
  have he := congrArg (fun P : T[X] => M.jet (derivative P)) M.equation
  simp only [map_add, derivative_mul, derivative_pow, map_mul, map_zero, map_pow,
    M.jet_x, M.jet_z, M.jet_t, zero_pow M.dpos.ne', zero_pow (Nat.sub_pos_of_lt M.hd).ne',
    zero_pow (Nat.sub_pos_of_lt M.hp).ne', zero_mul, mul_zero, add_zero] at he
  simpa only [mul_assoc, h₀, mul_zero, add_zero] using he

variable {a b : T} {P : T[X]}

private theorem jet_constants (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    M.jet (C a) = 0 ∧ M.jet (C b) = 0 := by
  have hr : IsLeftRegular (M.jet (derivative P)) := by
    apply Jet.regular M.qpos
    rw [M.jet_residue, Ne, M.plane_zero]
    exact derivative_not_mem (k := k) M.locus_prime.ne_top h hm hp
  have hu := M.jet_derivative h
  rw [hx, form, derivative_add, derivative_mul, derivative_C, derivative_C,
    zero_mul, zero_add, add_zero, map_mul, mul_comm] at hu
  have ha : M.jet (C a) = 0 := hr (hu.trans (mul_zero _).symm)
  have he := M.jet_x
  rw [hx, form, map_add, map_mul, ha, zero_mul, zero_add] at he
  exact ⟨ha, he⟩

private theorem shifted_z (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    (M.jet (derivative M.z))^p = 0 := by
  let ψ := shift M.jet.toRingHom
  obtain ⟨ha,hb⟩ := M.jet_constants hm hp hx h
  have h₀ : ψ M.x = 0 := by
    rw [hx, form, map_add, map_mul, shift_C, shift_C]
    change C (M.jet (C a)) * _ + C (M.jet (C b)) = 0
    rw [ha,hb,map_zero,zero_mul,zero_add]
  have ht : C (Jet.variableT k[X][X] q) ∣ ψ M.t :=
    shift_dvd _ (fun i => M.jet_divides (coefficients_of_extended h M.t_mem i))
  have ht₀ := pow_dvd_pow_of_dvd ht q
  rw [← map_pow, Jet.T_pow, map_zero, zero_dvd_iff] at ht₀
  have he := congrArg ψ M.equation
  rw [map_add, map_add, map_add, map_mul, map_pow, map_pow, map_pow, h₀,
    zero_pow M.dpos.ne', zero_mul, zero_add, zero_add, ht₀, add_zero, map_zero] at he
  have hh := coeff_power_zero he (show (ψ M.z).coeff 0 = 0 by rw [shift_zero]; exact M.jet_z)
  rw [shift_one] at hh
  exact hh

theorem derivative_z_line (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    derivative M.z ∈ M.firstLine := by
  obtain ⟨r,s,u,he⟩ := M.decompose (a := derivative M.z) (M.plane_stable h _ M.z_mem)
  have hz := M.shifted_z hm hp hx h
  rw [he, map_add, map_mul, M.jet_x, mul_zero, zero_add, map_add, map_mul, M.jet_z,
    mul_zero, zero_add, map_mul, M.jet_t] at hz
  have hu : u ∈ M.locus := by
    rw [← M.plane_zero, ← M.jet_residue]
    exact Jet.test M.hpq hz
  have hut : u*M.t ∈ M.locus^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hu M.t_mem
  rw [he]
  exact M.firstLine.add_mem (M.firstLine.mul_mem_left _ (M.square_firstLine M.x_square))
    (M.firstLine.add_mem (M.firstLine.mul_mem_left _ M.z_firstLine) (M.square_firstLine hut))

theorem firstLine_stable (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    Stable (translation k T) M.firstLine := by
  intro u hu
  obtain ⟨r, hr, s, hs, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hs
  rw [hv, map_add]
  apply M.firstLine.add_mem (M.square_firstLine ((M.plane_stable h).square r hr))
  change derivative (M.z * v) ∈ _
  rw [derivative_mul]
  exact M.firstLine.add_mem (M.firstLine.mul_mem_right _ (M.derivative_z_line hm hp hx h))
    (M.firstLine.mul_mem_right _ M.z_firstLine)

end Presentation
end KorasRussell.Cylinders.Separated
