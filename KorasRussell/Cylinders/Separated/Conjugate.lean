module

public import KorasRussell.Cylinders.Separated.Presentation

/-!
# Comparing the two generators of a cusp

Over any commutative ring a regular generator of the cusp ideal remains
associated to its smaller-order coordinate. This applies also to the
non-reduced rings occurring in the finite correspondence.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {A : Type*} [CommRing A] {p q : ℕ}

theorem cusp_unit {s z t : A} (hr : IsLeftRegular s) (h : z^p + t^q = 0)
    (hp : 0 < p) (hpq : p < q) (hz : s ∣ z) (ht : s ∣ t) (hs : s ∈ Ideal.span {z,t}) :
    ∃ u, IsUnit u ∧ t = s*u := by
  obtain ⟨v,rfl⟩ := hz
  obtain ⟨u,rfl⟩ := ht
  obtain ⟨a,b,he⟩ := Ideal.mem_span_pair.mp hs
  have hc : IsCoprime u v := by
    refine ⟨b,a,hr ?_⟩
    dsimp only
    rw [mul_one]
    exact (by ring : s * (b*u + a*v) = a*(s*v) + b*(s*u)).trans he
  have hd : v^p = -(s^(q-p) * u^q) := by
    apply hr.pow p
    dsimp only
    rw [mul_neg, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hpq.le, ← mul_pow, ← mul_pow]
    exact eq_neg_of_add_eq_zero_left h
  refine ⟨u, (hc.pow_right (n := p)).isUnit_of_dvd ?_, rfl⟩
  rw [hd]
  exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_pow_self u (hp.trans hpq).ne') _)

namespace Presentation

universe u

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T] {d : ℕ}
variable (M : Presentation k T p q d)

theorem cusp_eq {η : T[X] →+* A} (hx : η M.x = 0) : η M.z ^ p + η M.t ^ q = 0 := by
  have h := congrArg η M.equation
  simpa only [map_add, map_mul, map_pow, map_zero, hx, zero_pow M.dpos.ne', zero_mul, zero_add]
    using h

theorem locus_image {η : T[X] →+* A} (hx : η M.x = 0) :
    M.locus.map η = Ideal.span {η M.z, η M.t} := by
  rw [locus, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton,
    hx, Ideal.span_insert_zero]

theorem compare_t {η ξ : T[X] →+* A} (he : η M.x = 0) (hf : ξ M.x = 0)
    (h : M.locus.map η = M.locus.map ξ)
    (hr : IsLeftRegular (η M.t)) (hd : η M.t ∣ η M.z) :
    ∃ u, IsUnit u ∧ ξ M.t = η M.t * u := by
  have hle : M.locus.map ξ ≤ Ideal.span {η M.t} := by
    rw [← h, M.locus_image he, Ideal.span_insert, sup_le_iff,
      Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨hd, le_rfl⟩
  apply cusp_unit hr (M.cusp_eq hf) M.ppos M.hpq
  · exact Ideal.mem_span_singleton.mp (hle (Ideal.mem_map_of_mem ξ M.z_mem))
  · exact Ideal.mem_span_singleton.mp (hle (Ideal.mem_map_of_mem ξ M.t_mem))
  · rw [← M.locus_image hf, ← h]
    exact Ideal.mem_map_of_mem η M.t_mem

theorem compare_power {η ξ : T[X] →+* A} (he : η M.x = 0) (hf : ξ M.x = 0)
    {n : ℕ} (ht : ξ M.t ^ n = η M.t ^ n) :
    ξ M.z ^ (p*n) = η M.z ^ (p*n) := by
  rw [pow_mul, pow_mul, eq_neg_of_add_eq_zero_left (M.cusp_eq hf),
    eq_neg_of_add_eq_zero_left (M.cusp_eq he), neg_pow (ξ M.t ^ q), neg_pow (η M.t ^ q), ← pow_mul, ← pow_mul,
    Nat.mul_comm q n, pow_mul, pow_mul, ht]

include M in
theorem epsilon_ne {ε : k} (hε : ε ^ q = -1) : ε ≠ 0 := by
  intro hz
  rw [hz, zero_pow M.qpos.ne'] at hε
  exact neg_ne_zero.mpr one_ne_zero hε.symm

theorem cusp_t_ne {ε : k} (hε : ε ^ q = -1) : M.cuspMap hε M.t ≠ 0 := by
  rw [M.cusp_t hε]
  exact mul_ne_zero ((_root_.map_ne_zero (algebraMap k _)).mpr (M.epsilon_ne hε))
    (pow_ne_zero _ (M.exceptional hε).prime.ne_zero)

theorem cusp_dvd {ε : k} (hε : ε ^ q = -1) : M.cuspMap hε M.t ∣ M.cuspMap hε M.z := by
  rw [M.cusp_t hε, M.cusp_z hε]
  refine ⟨algebraMap k _ ε⁻¹ * parameter k ^ (q-p), ?_⟩
  rw [mul_mul_mul_comm, ← map_mul, mul_inv_cancel₀ (M.epsilon_ne hε), map_one, one_mul,
    ← pow_add, Nat.add_sub_of_le M.hpq.le]

end Presentation
end KorasRussell.Cylinders.Separated
