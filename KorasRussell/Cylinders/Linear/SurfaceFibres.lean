module

public import KorasRussell.Cylinders.Linear.PrimePersistence
public import KorasRussell.Cylinders.Linear.Columns

/-!
# The level function on each chosen surface

For a prime divisor f of the slope, pass to T/(f). All scalar translates
of b are nonunits there, and all but finitely many are prime.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Linear

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]

abbrev Surface (f : T) := T ⧸ Ideal.span {f}

def reduceAt (k : Type*) [Field k] [Algebra k T] (f : T) : T →ₐ[k] Surface f :=
  Ideal.Quotient.mkₐ k _

theorem reduceAt_surjective (f : T) : Function.Surjective (reduceAt k f) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem reduceAt_zero {f t : T} : reduceAt k f t = 0 ↔ f ∣ t :=
  Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem surface_domain {f : T} (hf : Prime f) : IsDomain (Surface f) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr ((Ideal.span_singleton_prime hf.ne_zero).mpr hf)

/-- Every ordinary fibre admits a presentation in the same polynomial algebra. -/
def HasFibres (k N : Type*) [Field k] [CommRing N] [Algebra k N] [Algebra k T] (x : T[X]) : Prop :=
  ∀ α : k, α ≠ 0 → ∃ ρ : T[X] →ₐ[k] N, Ordinary ρ (x - algebraMap k _ α)

variable {a b f : T} {ρ : T[X] →ₐ[k] N} {l : N}

private theorem image_divisible (h : ∀ H, ρ H = 0 ↔ linear a b ∣ H) (hf : f ∣ a)
    {t : T} (hd : reduceAt k f b ∣ reduceAt k f t) : coeffMap ρ f ∣ coeffMap ρ t := by
  obtain ⟨u, hu⟩ := hd
  obtain ⟨v,rfl⟩ := reduceAt_surjective (k := k) f u
  rw [← map_mul, ← sub_eq_zero, ← map_sub, reduceAt_zero] at hu
  have hb : coeffMap ρ f ∣ coeffMap ρ b := by
    have hu := dvd_mul_of_dvd_left (_root_.map_dvd (coeffMap ρ) hf) (ρ X)
    rwa [linear_relation h, map_neg, dvd_neg] at hu
  have h₀ := _root_.map_dvd (coeffMap ρ) hu
  rw [map_sub, map_mul] at h₀
  exact (dvd_sub_left (dvd_mul_of_dvd_left hb _)).mp h₀

private theorem level_nonunit (h : ∀ H, ρ H = 0 ↔ linear a b ∣ H) (hf : f ∣ a)
    (hu : ¬ IsUnit (coeffMap ρ f)) : ¬ IsUnit (reduceAt k f b) := by
  intro hi
  apply hu
  exact isUnit_of_dvd_unit (image_divisible h hf hi.dvd) (isUnit_one.map (coeffMap ρ))

private theorem level_prime (h : Ordinary ρ (linear a b)) (hf : f ∣ a)
    (hpr : Prime (coeffMap ρ f)) (hb : reduceAt k f b ≠ 0) : Prime (reduceAt k f b) := by
  have he (t : T) : reduceAt k f b ∣ reduceAt k f t ↔ coeffMap ρ f ∣ coeffMap ρ t := by
    refine ⟨image_divisible h.kernel hf, ?_⟩
    rintro ⟨u, hu⟩
    obtain ⟨H, rfl⟩ := h.surjective u
    obtain ⟨v,w,hw⟩ := descend_product h.kernel ⟨H, hu⟩
    refine ⟨reduceAt k f w, ?_⟩
    rw [hw, map_add, map_mul, map_mul, reduceAt_zero.mpr (dvd_refl _), zero_mul, zero_add]
  refine ⟨hb, level_nonunit h.kernel hf hpr.not_isUnit, ?_⟩
  intro u v huv
  obtain ⟨u, rfl⟩ := reduceAt_surjective (k := k) f u
  obtain ⟨v, rfl⟩ := reduceAt_surjective (k := k) f v
  rwa [← map_mul, he, map_mul, hpr.dvd_mul, ← he, ← he] at huv

variable [IsDomain T]

theorem Column.nonunit (hc : Column ρ a b l f) (h : Exceptional ρ (linear a b) l)
    (ha : a ≠ 0) (ho : HasFibres k N (linear a b)) (α : k) :
    ¬ IsUnit (reduceAt k f b - algebraMap k (Surface f) α) := by
  by_cases hα : α = 0
  · rw [hα, map_zero, sub_zero]
    exact level_nonunit h.kernel hc.divides
      (fun hu => h.prime.not_isUnit (isUnit_of_dvd_unit hc.vanishes hu))
  obtain ⟨τ, hτ⟩ := ho α hα
  rw [subtract] at hτ
  rw [← (reduceAt k f).commutes, ← map_sub]
  exact level_nonunit hτ.kernel hc.divides (nonunit_on_fibre hτ ha hc.prime)

theorem Column.nonscalar (hc : Column ρ a b l f) (h : Exceptional ρ (linear a b) l)
    (ha : a ≠ 0) (ho : HasFibres k N (linear a b)) (α : k) :
    reduceAt k f b ≠ algebraMap k (Surface f) α := by
  intro he
  apply hc.nonunit h ha ho (α-1)
  rw [he, map_sub, map_one, sub_sub_cancel]
  exact isUnit_one

theorem Column.generic [UniqueFactorizationMonoid T] [IsNoetherianRing T]
    [IsDomain N] [UniqueFactorizationMonoid N]
    (hc : Column ρ a b l f) (h : Exceptional ρ (linear a b) l)
    (ha : a ≠ 0) (ho : HasFibres k N (linear a b)) :
    ∃ S : Set k, S.Finite ∧ ∀ α : k, α ∉ S →
      Prime (reduceAt k f b - algebraMap k (Surface f) α) := by
  obtain ⟨S, hS, hs⟩ := generic_prime (k := k) (N := N) ha hc.prime b
  refine ⟨insert 0 S, hS.insert _, fun α hα => ?_⟩
  have hn := not_or.mp (mt Set.mem_insert_iff.mpr hα)
  obtain ⟨τ, hτ⟩ := ho α hn.1
  have hp := hs α hn.2 τ hτ
  have hne := sub_ne_zero.mpr (hc.nonscalar h ha ho α)
  rw [subtract] at hτ
  rw [← (reduceAt k f).commutes, ← map_sub] at hne ⊢
  exact level_prime hτ hc.divides hp hne

end KorasRussell.Cylinders.Linear
