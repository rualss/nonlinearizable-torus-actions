module

public import KorasRussell.Cylinders.Separated.AnotherRoot
public import KorasRussell.Cylinders.Separated.PowerObstruction

/-!
# Scalar polynomial arguments

Normalize a nonconstant scalar polynomial to be monic. The nonvertical
projection forces the free variable to take a scalar value on the
distinguished plane. The polynomial centred at this value then has only
one root, a case ruled out by the rotation argument.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]

omit [Algebra k T] in
theorem monic_center [Nontrivial T] {P : T[X]} (hm : P.Monic) (hp : 0 < P.natDegree) (c : T) :
    (P - C c).Monic := by
  apply hm.sub_of_left
  apply degree_C_le.trans_lt
  rw [degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hp

omit [Algebra k T] in
theorem center (a b c : T) (P : T[X]) : form a b P = form a (b+a*c) (P-C c) := by
  rw [form, form, map_add, map_mul]
  ring

namespace Presentation

variable [CharZero k] [IsAlgClosed k]
variable {p q d : ℕ} (M : Presentation k T p q d)
variable {a b : T} {P : T[X]} {Q : k[X]}

theorem nonvertical (hm : P.Monic) (hp : 0 < P.natDegree)
    (ha : a ≠ 0) (hx : M.x = form a b P) : (M.locus.comap C).map C ≠ M.locus := by
  have := M.coefficients.1
  apply M.not_vertical (monic_center hm hp (P.eval 0)) _ _ ha (hx.trans (center a b _ P))
  · rwa [natDegree_sub_C]
  · rw [eval_sub, eval_C, sub_self]

private theorem monic_case (hm : Q.Monic) (hq : 2 ≤ Q.natDegree)
    (ha : a ≠ 0) (hx : M.x = form a b (Q.map (algebraMap k T))) : False := by
  obtain ⟨hDom,hFac,_,_⟩ := M.coefficients
  have hpos : 0 < Q.natDegree := by omega
  have hp : 0 < (Q.map (algebraMap k T)).natDegree := by rwa [natDegree_map]
  obtain ⟨hpr,hd⟩ := M.critical hp ha hx (M.nonvertical (hm.map _) hp ha hx)
  obtain ⟨c,hc⟩ := M.scalar_value hpos hd
  let G := Q - C (Q.eval c)
  have he : M.x = form a (b+a*algebraMap k T (Q.eval c)) (G.map (algebraMap k T)) := by
    rw [hx, center a b (algebraMap k T (Q.eval c)), show G = Q - C (Q.eval c) from rfl,
      Polynomial.map_sub, map_C]
  have hg : G.eval c = 0 := by rw [show G = Q - C (Q.eval c) from rfl, eval_sub, eval_C, sub_self]
  have hn : 2 ≤ G.natDegree := by rwa [show G = Q - C (Q.eval c) from rfl, natDegree_sub_C]
  have hd' : derivative (G.map (algebraMap k T)) ∈ M.locus := by
    rw [show G = Q - C (Q.eval c) from rfl, Polynomial.map_sub, map_C, derivative_sub,
      derivative_C, sub_zero]
    exact hd
  have hu : ∀ a : k, G.eval a = 0 → a = c := fun _ h => M.unique_root hc hpr he hn hd' hg h
  have hh : G = (X-C c)^G.natDegree := single_root (monic_center hm hpos _) hu
  rw [hh] at he
  rw [Polynomial.map_pow, Polynomial.map_sub, map_C, map_X] at he
  exact M.excluded_power hn hc he

theorem excluded_scalar (hq : 0 < Q.natDegree) (ha : a ≠ 0)
    (hx : M.x = form a b (Q.map (algebraMap k T))) : False := by
  have := M.coefficients.1
  have hh : Q.natDegree ≠ 1 := by
    have hu : M.x.natDegree ≠ 1 :=
      cylinderXNotLinear k T p q d M.hp M.hq M.hc M.hd M.change
    rwa [hx, degree_form ha, natDegree_map] at hu
  have hn : 2 ≤ Q.natDegree := by omega
  have hne := ne_zero_of_natDegree_gt hq
  have hl := leadingCoeff_ne_zero.mpr hne
  have hn' : 2 ≤ (Q * C Q.leadingCoeff⁻¹).natDegree := by
    rw [mul_comm, natDegree_C_mul (inv_ne_zero hl)]
    exact hn
  have ha' := mul_ne_zero ha ((_root_.map_ne_zero (algebraMap k T)).mpr hl)
  apply M.monic_case (monic_mul_leadingCoeff_inv hne) hn' ha' (b := b)
  rw [hx, form, form, Polynomial.map_mul, map_C, map_mul C, mul_mul_mul_comm,
    ← map_mul, ← map_mul, mul_inv_cancel₀ hl, map_one, map_one, mul_one]

end Presentation
end KorasRussell.Cylinders.Separated
