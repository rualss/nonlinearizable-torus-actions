module

public import KorasRussell.CyclicCovers.Projection.Bound
public import KorasRussell.CyclicCovers.Projection.Field

/-! # The only nonvertical degree-three pattern for the cubic family -/

@[expose] public section

open Polynomial
open KorasRussell.Discriminant (residue)
open KorasRussell.PolynomialCover.Splitting (FibreField)

namespace KorasRussell.PolynomialCover.Projection

theorem cubic_pattern {K F : Type*} [Field K] [IsAlgClosed K] [Field F] (κ : K →+* F)
    {d : ℕ} (hd : 2 ≤ d) {g y z t h : F[X]} (hh : Irreducible h) (hhdeg : h.natDegree = 1)
    (he : g + g ^ d * y + z ^ 2 + t ^ 3 = 0)
    (hg : g ≠ 0) (hn : g.natDegree ≤ 3) (hx : h ^ 2 ∣ g) (hz : h ∣ z) (ht : h ∣ t)
    (hpow : ∀ m : ℕ, 2 ≤ m → ∀ H : F[X], H ^ m ≠ g) :
    ∃ r : F[X], r.natDegree = 1 ∧ ¬ h ∣ r ∧ g = h ^ 2 * r := by
  have hx' := (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans hx
  have hgt : ¬g.natDegree ≤ 1 * 2 * h.natDegree := by
    intro hle
    have H := degree_divisibility κ (by decide : 0 < 2) hd (by decide : 1*2 < 1*3)
      _ _ _ _ h hh he hx' (by rwa [pow_one]) (by rwa [pow_one]) hg hpow hle
    rw [hhdeg] at H
    exact (by decide : ¬ 2 ∣ 1) H
  obtain ⟨r, hr⟩ := hx
  have hr0 := right_ne_zero_of_mul (show h ^ 2 * r ≠ 0 by rwa [← hr])
  have hdeg := congrArg natDegree hr
  rw [natDegree_mul (pow_ne_zero _ hh.ne_zero) hr0, natDegree_pow, hhdeg] at hdeg
  refine ⟨r, by omega, ?_, hr⟩
  intro hdiv
  have h3 : h ^ 3 ∣ g := by rw [hr, pow_succ]; exact mul_dvd_mul_left _ hdiv
  have h3z : h ^ 3 ∣ z ^ 2 := by
    have hz' : z ^ 2 = -(g + g ^ d * y + t ^ 3) := by linear_combination he
    rw [hz', dvd_neg]
    exact dvd_add (dvd_add h3 (dvd_mul_of_dvd_left (dvd_pow h3 (by omega)) _))
      (pow_dvd_pow_of_dvd ht _)
  have hz2 : h ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := hz
    rw [ha, mul_pow, pow_succ h 2, mul_dvd_mul_iff_left (pow_ne_zero _ hh.ne_zero)] at h3z
    rw [ha, pow_two]
    exact mul_dvd_mul_left _ (hh.prime.dvd_of_dvd_pow h3z)
  rw [add_right_comm _ (z ^ 2)] at he
  have H := degree_divisibility κ (by decide : 0 < 3) hd (by decide : 1*3 < 2*2)
    _ _ _ _ h hh he hx' (by rwa [pow_one]) hz2 hg hpow (by omega)
  rw [hhdeg] at H
  exact (by decide : ¬ 3 ∣ 1) H

/-- For exponents two and three, a nonvertical projection in degree
three is birational, and the reduced marked polynomial has a double
root at its generic point and a distinct simple root. -/
theorem cubic_projection {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing T] [Algebra K T] (d k : ℕ) (hd : 2 ≤ d)
    (e : Base K 2 3 d k ≃ₐ[K] T[X]) (g : T[X]) (he : e (marked K 2 3 d k) = g)
    (hn : g.natDegree = 3) (hne : ((locusIn e).comap C).map C ≠ locusIn e) :
    ∃ (f : T) (h r : (FibreField f)[X]), Prime f ∧
      (locusIn e).comap C = Ideal.span {f} ∧ h.Monic ∧ h.natDegree = 1 ∧
      (∀ P : T[X], P ∈ locusIn e ↔ h ∣ P.map (residue f)) ∧
      r.natDegree = 1 ∧ ¬ h ∣ r ∧ g.map (residue f) = h ^ 2 * r := by
  obtain ⟨f,h,hf,hI,hm,hi,hh,hg,hx,hpow,hle,_⟩ :=
    projection_contact 2 3 d k (by decide) (by decide) (by decide) hd e g he (by omega) hne
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let y := e (MvPolynomial.C (KR.y K 2 3 d))
  let z := e (MvPolynomial.C (KR.z K 2 3 d))
  let t := e (MvPolynomial.C (KR.t K 2 3 d))
  have hr : g + g ^ d * y + z ^ 2 + t ^ 3 = 0 := by
    rw [← he]
    have h' := congrArg (fun a : KR K 2 3 d ↦ e (MvPolynomial.C a)) (KR.rel K 2 3 d)
    simpa only [map_add, map_mul, map_pow, map_zero] using! h'
  have hr' := congrArg (Polynomial.map (residue f)) hr
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_zero] at hr'
  have hL : locusIn e = Ideal.span {g,z,t} := by
    rw [← he, locusIn, specialLocus, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
    rfl
  have hz : h ∣ z.map (residue f) := (hh _).mp (by rw [hL]; exact Ideal.subset_span (by simp))
  have ht : h ∣ t.map (residue f) := (hh _).mp (by rw [hL]; exact Ideal.subset_span (by simp))
  have hdeg := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have heq : h.natDegree = 1 := by omega
  obtain ⟨r,h1,h2,h3⟩ := cubic_pattern ((residue f).comp (algebraMap K T)) hd hi heq hr' hg
    (natDegree_map_le.trans_eq hn) hx hz ht hpow
  exact ⟨f,h,r,hf,hI,hm,heq,hh,h1,h2,h3⟩

end KorasRussell.PolynomialCover.Projection
