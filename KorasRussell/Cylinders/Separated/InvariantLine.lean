module

public import KorasRussell.Cylinders.Linear.TopDerivation
public import KorasRussell.Cylinders.Separated.Tangent

/-!
# Invariant lines in the conormal module

A stable free rank-one subquotient of ideals cannot acquire a nonzero
logarithmic derivative under a locally nilpotent derivation. We use only
the action induced on the integral quotient by the annihilator.
-/

@[expose] public section
noncomputable section

open KorasRussell.LND

namespace KorasRussell.Cylinders.Separated

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
variable {D : Derivation k A A} {I J : Ideal A}

def Stable (D : Derivation k A A) (I : Ideal A) : Prop := ∀ u ∈ I, D u ∈ I

theorem Stable.square (h : Stable D I) : Stable D (I^2) := by
  intro u hu
  rw [pow_two] at *
  refine Submodule.mul_induction_on hu ?_ ?_
  · intro a ha b hb
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
    exact (I*I).add_mem (Ideal.mul_mem_mul ha (h b hb)) (Ideal.mul_mem_mul hb (h a ha))
  · intro a b ha hb
    rw [map_add]
    exact (I*I).add_mem ha hb

private theorem Stable.induced (h : Stable D I) (hn : LocallyNilpotent D) :
    ∃ E : Derivation k (A ⧸ I) (A ⧸ I), LocallyNilpotent E ∧
      Function.Semiconj (Ideal.Quotient.mkₐ k I) D E := by
  let π := Ideal.Quotient.mkₐ k I
  have hh (a : A) (ha : π a = 0) : π (D a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (h a (Ideal.Quotient.eq_zero_iff_mem.mp ha))
  have hs : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  let E := Derivation.liftOfSurjective hs (d := D) hh
  have he : Function.Semiconj π D E := fun a =>
    (Derivation.liftOfSurjective_apply hs hh a).symm
  refine ⟨E, fun u => ?_, he⟩
  obtain ⟨a,rfl⟩ := hs u
  obtain ⟨n,h₀⟩ := hn a
  exact ⟨n, by rw [← he.iterate_right n _, h₀, map_zero]⟩

private theorem nonzero_sum [CharZero k] [IsDomain A] (hn : LocallyNilpotent D)
    {t c : A} (ht : t ≠ 0) (hc : c ≠ 0) : D t + t*c ≠ 0 := by
  intro he
  have hf : t ∣ D t := (add_eq_zero_iff_eq_neg.mp he) ▸
    dvd_neg.mpr (dvd_mul_right _ _)
  rw [noLogDerivative _ hn _ hf, zero_add] at he
  exact mul_ne_zero ht hc he

/-- If the generator of a free line in the quotient has derivative on
that line, the derivative vanishes in the quotient. -/
theorem invariant_line [CharZero k] (hI : I.IsPrime) (hi : Stable D I)
    (hj : Stable D J) (hn : LocallyNilpotent D) {u c : A}
    (hcancel : ∀ a : A, a*u ∈ J → a ∈ I)
    (h : D u - c*u ∈ J) : c ∈ I := by
  by_contra hc
  have : IsDomain (A ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr hI
  let π := Ideal.Quotient.mkₐ k I
  have hc' : π c ≠ 0 := Ideal.Quotient.eq_zero_iff_mem.not.mpr hc
  obtain ⟨E,hE,he⟩ := hi.induced hn
  have hπ : Function.Semiconj π D E := he
  have hrec (n : ℕ) (v t : A) (hv : v - t*u ∈ J) (ht : π t ≠ 0) : D^[n] v ≠ 0 := by
    induction n generalizing v t with
    | zero =>
      intro he
      change v = 0 at he
      rw [he, zero_sub, Ideal.neg_mem_iff] at hv
      exact ht (Ideal.Quotient.eq_zero_iff_mem.mpr (hcancel _ hv))
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      apply ih (D v) (D t + t*c)
      · have hh := J.add_mem (hj _ hv) (J.mul_mem_left t h)
        rw [map_sub, D.leibniz, smul_eq_mul, smul_eq_mul] at hh
        convert hh using 1
        ring
      · rw [map_add, map_mul, hπ _]
        exact nonzero_sum hE ht hc'
  obtain ⟨n,hn⟩ := hn u
  exact hrec n u 1 (by rw [one_mul, sub_self]; exact J.zero_mem) (by rw [map_one]; exact one_ne_zero) hn

end KorasRussell.Cylinders.Separated
