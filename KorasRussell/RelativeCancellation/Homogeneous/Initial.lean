module

public import KorasRussell.RelativeCancellation.Homogeneous.Scaling
public import KorasRussell.RelativeCancellation.Homogeneous.Saturation

/-!
# Removing low-weight constant terms

The saturation of the marked algebra is stable under taking components.
We subtract its terms from an open generator until the first remaining
component is relatively transcendental.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Relative.Homogeneous.Scaling

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
variable {ρ : Scaling k B} {u v w s : B} {a b d : ℕ}

theorem components (ρ : Scaling k B) (p : B) :
    ∑ i ∈ (ρ.map p).support, (ρ.map p).coeff i = p := by
  have he := ρ.eval_one p
  simpa only [eval_eq_sum, sum_def, one_pow, mul_one] using he

theorem Pure.coeff (h : ρ.Pure w d) (i : ℕ) :
    (ρ.map w).coeff i = if i = d then w else 0 := by
  rw [h, mul_comm, coeff_C_mul_X_pow]

theorem Pure.coeff_mem (h : ρ.Pure w d) (A : Subalgebra k B) (hw : w ∈ A) (i : ℕ) :
    (ρ.map w).coeff i ∈ A := by
  rw [h.coeff]
  split
  · exact hw
  · exact A.zero_mem

theorem base_coeff (hu : ρ.Pure u a) (hv : ρ.Pure v b) (hw : w ∈ base k u v)
    (i : ℕ) : (ρ.map w).coeff i ∈ base k u v := by
  let A := base k u v
  induction hw using Algebra.adjoin_induction generalizing i with
  | mem t ht =>
    rcases Set.mem_insert_iff.mp ht with rfl | ht
    · exact hu.coeff_mem _ (left_mem k _ _) i
    · obtain rfl := Set.mem_singleton_iff.mp ht
      exact hv.coeff_mem _ (right_mem k _ _) i
  | algebraMap c => exact (ρ.pure_scalar c).coeff_mem _ (A.algebraMap_mem _) i
  | add p q _ _ hp hq =>
    rw [map_add, coeff_add]
    exact A.add_mem (hp i) (hq i)
  | mul p q _ _ hp hq =>
    rw [map_mul, coeff_mul]
    exact A.sum_mem (fun j _ => A.mul_mem (hp j.1) (hq j.2))

theorem saturation_coeff (hu : ρ.Pure u a) (hv : ρ.Pure v b)
    (hw : w ∈ saturatedBase k u v) (i : ℕ) : (ρ.map w).coeff i ∈ saturatedBase k u v := by
  obtain ⟨n,hn⟩ := hw
  have hh := base_coeff hu hv hn (i + (a+b)*n)
  rw [map_mul, ((hu.mul hv).pow n), mul_assoc, coeff_X_pow_mul, coeff_C_mul] at hh
  exact ⟨n,hh⟩

theorem peel (hρ : ρ.Graded) (hw : w ∉ saturatedBase k u v) :
    ∃ c ∈ saturatedBase k u v, ∃ d : ℕ, ∃ t ∉ saturatedBase k u v,
      ρ.Starts (w-c) d t := by
  classical
  have he : ∃ n : ℕ, (ρ.map w).coeff n ∉ saturatedBase k u v := by
    by_contra! h
    exact hw (ρ.components w ▸ (saturatedBase k u v).sum_mem
      (fun i (_ : i ∈ (ρ.map w).support) => h i))
  let d := Nat.find he
  let c := ∑ i ∈ Finset.range d, (ρ.map w).coeff i
  have hc : c ∈ saturatedBase k u v := by
    apply Subalgebra.sum_mem
    intro i hi
    exact not_not.mp (Nat.find_min he (Finset.mem_range.mp hi))
  have hscale (i : ℕ) : (ρ.map c).coeff i =
      if i < d then (ρ.map w).coeff i else 0 := by
    unfold c
    rw [map_sum, ← Polynomial.lcoeff_apply, map_sum]
    simp only [lcoeff_apply, fun j => (hρ w j).coeff i, Finset.sum_ite_eq, Finset.mem_range]
  refine ⟨c,hc,d,_, Nat.find_spec he, ?_⟩
  have hlow (i : ℕ) (hi : i < d) : (ρ.map (w-c)).coeff i = 0 := by
    rw [map_sub, coeff_sub, hscale, ite_eq_left hi, sub_self]
  have hstart := ρ.starts_of_coeff (w-c) d hlow
  rw [map_sub, coeff_sub, hscale, ite_eq_right (lt_irrefl d), sub_zero] at hstart
  exact hstart

theorem congruent_starts (hs : ρ.Pure s d) (hu : ρ.Pure u a) (hv : ρ.Pure v b)
    (h : d < a+b) (hw : u*v ∣ w - s) : ρ.Starts w d s := by
  obtain ⟨q,hq⟩ := hw
  have h₀ := (((hu.mul hv).starts.mul (ρ.starts_any q)).drop
    (by simpa only [add_zero] using h))
  rw [sub_eq_iff_eq_add.mp hq]
  simpa only [zero_add] using h₀.add hs.starts

end KorasRussell.Relative.Homogeneous.Scaling
