module

public import KorasRussell.Cylinders.Separated.Detection
public import KorasRussell.Cylinders.Separated.FibreNorm
public import KorasRussell.Cylinders.Linear.SurfaceFibres

/-!
# Scalar levels after a separated polynomial change

The slope primes need not remain irreducible on the ordinary fibres.
It suffices that they are squarefree there and that any one component
detects divisibility of the coefficient functions by the entire divisor.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]
variable {a b f c : T} {ρ : T[X] →ₐ[k] N} {l : N} {P : T[X]}

private theorem image_divisible (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F) (hf : f ∣ a)
    {t : T} (ht : reduceAt k f b ∣ reduceAt k f t) : coeffMap ρ f ∣ coeffMap ρ t := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,rfl⟩ := reduceAt_surjective (k := k) f u
  rw [← map_mul, ← sub_eq_zero, ← map_sub, reduceAt_zero] at hu
  have he := _root_.map_dvd (coeffMap ρ) hu
  rw [map_sub, map_mul] at he
  exact (dvd_sub_left (dvd_mul_of_dvd_left (coeff_divides_constant h hf) _)).mp he

private theorem level_nonunit (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F) (hf : f ∣ a)
    (hu : ¬ IsUnit (coeffMap ρ f)) : ¬ IsUnit (reduceAt k f b) := fun hv =>
  hu (isUnit_of_dvd_unit (image_divisible h hf hv.dvd) (isUnit_one.map (coeffMap ρ)))

variable [IsDomain T]

private theorem ordinary_nonunit (ha : a ≠ 0) (hp : 0 < P.natDegree) (hf : Prime f)
    (h : Ordinary ρ (form a b P)) : ¬ IsUnit (coeffMap ρ f) := by
  intro hu
  obtain ⟨c,hc⟩ := h.units _ hu
  have hi := coeff_injective hp ha h.kernel
  have he : algebraMap k T c = f := hi (((coeffMap ρ).commutes c).trans hc)
  have hc' : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at he
    exact hf.ne_zero he.symm
  exact hf.not_isUnit (he ▸ (isUnit_iff_ne_zero.mpr hc').map (algebraMap k T))

theorem nonunit_levels (ha : a ≠ 0) (hp : 0 < P.natDegree)
    (hf : Column ρ a b l f) (h : Exceptional ρ (form a b P) l)
    (ho : HasFibres k N (form a b P)) (α : k) :
    ¬ IsUnit (reduceAt k f b - algebraMap k (Surface f) α) := by
  by_cases hα : α = 0
  · rw [hα, map_zero, sub_zero]
    exact level_nonunit h.kernel hf.divides
      (fun hu => h.prime.not_isUnit (isUnit_of_dvd_unit hf.vanishes hu))
  obtain ⟨τ,hτ⟩ := ho α hα
  rw [form_sub] at hτ
  rw [← (reduceAt k f).commutes, ← map_sub]
  exact level_nonunit hτ.kernel hf.divides (ordinary_nonunit ha hp hf.prime hτ)

theorem nonscalar (ha : a ≠ 0) (hp : 0 < P.natDegree)
    (hf : Column ρ a b l f) (h : Exceptional ρ (form a b P) l)
    (ho : HasFibres k N (form a b P)) (α : k) :
    reduceAt k f b ≠ algebraMap k (Surface f) α := by
  intro he
  apply nonunit_levels ha hp hf h ho (α-1)
  rw [he, map_sub, map_one, sub_sub_cancel]
  exact isUnit_one

variable [UniqueFactorizationMonoid T] [IsDomain N] [UniqueFactorizationMonoid N]

private theorem level_prime {r : ℕ} (hm : P.Monic) (hp : 0 < P.natDegree)
    (hP : P.eval 0 = 0) (ha : a ≠ 0) (h : Ordinary ρ (form a b P)) (hf : Prime f)
    (hfa : f ∣ a) (hac : a = f^r*c) (hc : IsRelPrime (coeffMap ρ f) (coeffMap ρ c))
    (hs : Squarefree (coeffMap ρ f)) (hb : reduceAt k f b ≠ 0) :
    Prime (reduceAt k f b) := by
  have hnu := ordinary_nonunit ha hp hf h
  obtain ⟨u,hu,hd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hs.ne_zero
  have he (t : T) : reduceAt k f b ∣ reduceAt k f t ↔ u ∣ coeffMap ρ t := by
    refine ⟨fun ht => hd.trans (image_divisible h.kernel hfa ht), ?_⟩
    intro ht
    obtain ⟨v, hv⟩ := component_divisibility hm hp ha h hf hac hc hs hu.not_isUnit hd ht
    obtain ⟨V,rfl⟩ := h.surjective v
    obtain ⟨s,t',he⟩ := descend_constant h.kernel hP hv
    refine ⟨reduceAt k f t', ?_⟩
    rw [he, map_add, map_mul, map_mul, reduceAt_zero.mpr (dvd_refl _), zero_mul, zero_add]
  refine ⟨hb, level_nonunit h.kernel hfa hnu, ?_⟩
  intro v w hvw
  obtain ⟨v,rfl⟩ := reduceAt_surjective (k := k) f v
  obtain ⟨w,rfl⟩ := reduceAt_surjective (k := k) f w
  rwa [← map_mul, he, map_mul, hu.prime.dvd_mul, ← he, ← he] at hvw

theorem generic_levels [IsNoetherianRing T] (hm : P.Monic) (hp : 0 < P.natDegree)
    (hP : P.eval 0 = 0) (ha : a ≠ 0) (hf : Column ρ a b l f)
    (h : Exceptional ρ (form a b P) l) (ho : HasFibres k N (form a b P))
    (hdet : Detects k (form a b P)) :
    ∃ U : Set k, U.Finite ∧ ∀ α : k, α ∉ U →
      Prime (reduceAt k f b - algebraMap k (Surface f) α) := by
  obtain ⟨c,hac,hfc⟩ := (hf.prime.finiteMultiplicity_iff_ne_zero.mpr ha).exists_eq_pow_mul_and_not_dvd
  have hn : ¬ C f ∣ C c := by
    intro hd
    exact hfc (by simpa using _root_.map_dvd (evalRingHom 0) hd)
  have hc := prime_C_iff.mpr hf.prime
  obtain ⟨U,hu,hU⟩ := generic_coprime (k := k) (N := N) (form a b P) hc hn
  obtain ⟨D,hD,hd⟩ := hdet f hf.prime
  obtain ⟨V,hv,hV⟩ := generic_coprime (k := k) (N := N) (form a b P) hc hd
  refine ⟨insert 0 (U ∪ V), (hu.union hv).insert _, fun α hα => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_union, not_or] at hα
  obtain ⟨τ,hτ⟩ := ho α hα.1
  have hτ' := hτ
  rw [form_sub] at hτ'
  have hu₀ : τ (C f) ≠ 0 := (map_ne_zero_iff _ (coeff_injective hp ha hτ'.kernel)).mpr
    hf.prime.ne_zero
  have hu' := hU α hα.2.1 τ hτ hu₀
  have hv' := hV α hα.2.2 τ hτ hu₀
  have hsq := fibre_squarefree D (by rw [map_sub, hD, D.map_algebraMap, sub_zero]) hτ hv'
  have he := sub_ne_zero.mpr (nonscalar ha hp hf h ho α)
  rw [← (reduceAt k f).commutes, ← map_sub] at he ⊢
  exact level_prime hm hp hP ha hτ' hf.prime hf.divides hac hu' hsq he

end KorasRussell.Cylinders.Separated
