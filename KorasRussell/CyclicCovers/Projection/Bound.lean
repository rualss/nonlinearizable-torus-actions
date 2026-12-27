module

public import KorasRussell.CyclicCovers.Projection.GenericPoint
public import KorasRussell.CyclicCovers.Projection.Sharp
public import KorasRussell.CyclicCovers.Verticality

/-!
# Projection degree and equality case

A nonvertical distinguished locus projects to a prime divisor. Its
generic point over that divisor is defined by a monic irreducible
polynomial `h`, whose `p`-th power divides the reduction of the marked
function. If the degree bound is sharp, `p` divides the degree of `h`.
-/

@[expose] public section

open Polynomial
open KorasRussell.Discriminant (residue)
open KorasRussell.PolynomialCover.Splitting (FibreField)

namespace KorasRussell.PolynomialCover.Projection

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]

theorem projected_bound [IsDomain T] [UniqueFactorizationMonoid T[X]]
    [IsNoetherianRing T[X]] {p q d : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hd : 2 ≤ d)
    (g y z t : T[X]) (he : g + g ^ d * y + z ^ p + t ^ q = 0)
    (hg : Prime g) (hn : 0 < g.natDegree)
    (hcover : ∀ m : ℕ, 2 ≤ m → UniqueFactorizationMonoid (Pullback (X ^ m : K[X]) g))
    (I : Ideal T[X]) [I.IsPrime] (hI : I = Ideal.span {g,z,t})
    (hne : (I.comap C).map C ≠ I) :
    ∃ (f : T) (h : (FibreField f)[X]), Prime f ∧ I.comap C = Ideal.span {f} ∧
      h.Monic ∧ Irreducible h ∧ (∀ P : T[X], P ∈ I ↔ h ∣ P.map (residue f)) ∧
      g.map (residue f) ≠ 0 ∧ h ^ p ∣ g.map (residue f) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ H : (FibreField f)[X], H ^ m ≠ g.map (residue f)) ∧
      p * h.natDegree ≤ g.natDegree ∧
      (p * h.natDegree = g.natDegree → p ∣ h.natDegree) := by
  have : CharZero T := (RingHom.charZero_iff (algebraMap K T).injective).mp inferInstance
  have hgI : g ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hzI : z ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have htI : t ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hb := locus_height_le_two g y z t (by omega) (by omega) hd he I hI
  have hs := in_square hp (by omega) hd he hgI hzI htI
  obtain ⟨f,h,hf,hfI,hm,hi,hh,hng⟩ := projected_equation I hb hne hg hn hgI hs
  have := (Ideal.span_singleton_prime hf.ne_zero).mpr hf
  let φ := residue f
  let κ := φ.comp (algebraMap K T)
  have hx := (hh _).mp hgI
  have hz := (hh _).mp hzI
  have ht := (hh _).mp htI
  have hpow (m : ℕ) (hm : 2 ≤ m) (H : (FibreField f)[X]) : H ^ m ≠ g.map φ := by
    have := hcover m hm
    exact power_forbidden (K := K) hp (by omega) hd hm g y z t he f hf h hi hx hz ht H
  have he' := congrArg (Polynomial.map φ) he
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_mul, Polynomial.map_zero] at he'
  have hdiv := branch_divides hd _ _ _ _ h he' hx (pow_dvd_pow_of_dvd hz p)
    ((pow_dvd_pow h hpq.le).trans (pow_dvd_pow_of_dvd ht q))
  have hle := (natDegree_le_of_dvd hdiv hng).trans (natDegree_map_le (f := φ))
  rw [natDegree_pow] at hle
  refine ⟨f,h,hf,hfI,hm,hi,hh,hng,hdiv,hpow,hle,fun heq ↦ ?_⟩
  apply degree_divisibility κ (by omega : 0 < p) hd (i := 1) (j := 1) (by omega : 1*p < 1*q)
    _ _ _ _ h hi he' hx (by rwa [pow_one]) (by rwa [pow_one]) hng hpow
  rw [one_mul, heq]
  exact natDegree_map_le

/-- The nonvertical projection bound, absence of powers, and sharp
divisibility for the actual Koras–Russell cylinder. -/
theorem projection_contact (p q d k : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (e : Base K p q d k ≃ₐ[K] T[X]) (g : T[X]) (he : e (marked K p q d k) = g)
    (hn : 0 < g.natDegree) (hne : ((locusIn e).comap C).map C ≠ locusIn e) :
    ∃ (f : T) (h : (FibreField f)[X]), Prime f ∧
      (locusIn e).comap C = Ideal.span {f} ∧ h.Monic ∧ Irreducible h ∧
      (∀ P : T[X], P ∈ locusIn e ↔ h ∣ P.map (residue f)) ∧
      g.map (residue f) ≠ 0 ∧ h ^ p ∣ g.map (residue f) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ H : (FibreField f)[X], H ^ m ≠ g.map (residue f)) ∧
      p * h.natDegree ≤ g.natDegree ∧
      (p * h.natDegree = g.natDegree → p ∣ h.natDegree) := by
  have hp0 : 0 < p := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨hdom, hfac, _, hpr⟩ := base_factoriality K p q d k hp0 hc hd0
  have := (coefficient_properties p q d k hp0 hc hd0 e).1
  have := e.toMulEquiv.uniqueFactorizationMonoid hfac
  have := isNoetherianRing_of_surjective _ _ e.toRingEquiv.toRingHom e.surjective
  let y := e (MvPolynomial.C (KR.y K p q d))
  let z := e (MvPolynomial.C (KR.z K p q d))
  let t := e (MvPolynomial.C (KR.t K p q d))
  have hg : Prime g := by
    rw [← he]
    apply (MulEquiv.prime_iff e).mpr
    have H := hpr 0
    rw [map_zero] at H
    exact (congrArg Prime (sub_zero (marked K p q d k))).mp H
  have hr : g + g ^ d * y + z ^ p + t ^ q = 0 := by
    rw [← he]
    have h := congrArg (fun a : KR K p q d ↦ e (MvPolynomial.C a)) (KR.rel K p q d)
    simpa only [map_add, map_mul, map_pow, map_zero] using! h
  have hI : locusIn e = Ideal.span {g,z,t} := by
    rw [← he, locusIn, specialLocus, Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq,
      Set.image_singleton]
    rfl
  have : (locusIn e).IsPrime := by
    have := specialLocus_prime K p q d k hp0 (by omega) hd0
    exact Ideal.map_isPrime_of_equiv e.toRingEquiv
  have hcover (m : ℕ) (_hm : 2 ≤ m) :
      UniqueFactorizationMonoid (Pullback (X ^ m : K[X]) g) :=
    (pullback_of_equiv p q d k e he _ hp0 hc hd0 (pow_ne_zero _ X_ne_zero)).2.1
  exact projected_bound hp hpq hd g y z t hr hg hn hcover _ hI hne

end KorasRussell.PolynomialCover.Projection
