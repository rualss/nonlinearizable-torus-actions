module

public import KorasRussell.CyclicCovers.ProjectedDegree
public import KorasRussell.CyclicCovers.SpecialLocusPrime

/-!
# Verticality of the singular locus in low degree

The polynomial decomposition is an arbitrary algebra equivalence to
`T[w]`. The only assumptions on `T` are that it is a commutative
algebra over the ground field. Verticality is expressed as extension
of the full defining ideal from `T`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover

variable {K T : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing T] [Algebra K T]
    (p q d k : ℕ)

/-- At a nonvertical projection the degree strictly exceeds the smaller
of two distinct contact orders. A contact order of two is available for
each coordinate whose derivative vanishes on the distinguished locus. -/
theorem nonvertical_degree (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (e : Base K p q d k ≃ₐ[K] T[X]) (hn : 0 < (e (marked K p q d k)).natDegree)
    {i j : ℕ} (hij : i * p ≠ j * q)
    (hi : i = 1 ∨ (i = 2 ∧ derivative (e (MvPolynomial.C (KR.z K p q d))) ∈ locusIn e))
    (hj : j = 1 ∨ (j = 2 ∧ derivative (e (MvPolynomial.C (KR.t K p q d))) ∈ locusIn e))
    (hne : ((locusIn e).comap C).map C ≠ locusIn e) :
    min (i * p) (j * q) < (e (marked K p q d k)).natDegree := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hd0 : 0 < d := by omega
  obtain ⟨hb, hf, _, hx⟩ := base_factoriality K p q d k hp0 hc hd0
  have := Function.Injective.isDomain e.symm e.symm.injective
  have := Function.Injective.isDomain (C : T →+* T[X]) C_injective
  have := e.toMulEquiv.uniqueFactorizationMonoid hf
  have := isNoetherianRing_of_surjective _ _ e.toRingEquiv.toRingHom e.surjective
  let g := e (marked K p q d k)
  let y := e (MvPolynomial.C (KR.y K p q d))
  let z := e (MvPolynomial.C (KR.z K p q d))
  let t := e (MvPolynomial.C (KR.t K p q d))
  let I := locusIn e
  have hg : Prime g := by
    apply (MulEquiv.prime_iff e).mpr
    have H := hx 0
    rw [map_zero] at H
    exact (congrArg Prime (sub_zero (marked K p q d k))).mp H
  have he : g + g ^ d * y + z ^ p + t ^ q = 0 := by
    have hr := congrArg (fun a : KR K p q d ↦ e (MvPolynomial.C a)) (KR.rel K p q d)
    simpa only [map_add, map_mul, map_pow, map_zero] using! hr
  have hI : I = Ideal.span {g,z,t} := by
    unfold I locusIn specialLocus
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton]
    rfl
  have hprime : I.IsPrime := by
    have := specialLocus_prime K p q d k hp0 hq0 hd0
    exact Ideal.map_isPrime_of_equiv e.toRingEquiv
  have hgI : g ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hzI : z ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have htI : t ∈ I := hI.symm ▸ Ideal.subset_span (by simp)
  have hheight := locus_height_le_two g y z t hp0 hq0 hd he I hI
  have hcover (m : ℕ) : UniqueFactorizationMonoid (Pullback (-(X ^ m : K[X])) g) :=
    (pullback_of_equiv p q d k e (x := g) rfl (-(X ^ m : K[X])) hp0 hc hd0
      (neg_ne_zero.mpr (pow_ne_zero _ X_ne_zero))).2.1
  rcases lt_or_gt_of_ne hij with h | h
  · rw [min_eq_left h.le]
    have := hcover p
    exact projected_degree_gt (K := K) hp hq hd h g y z t he hg hn I hheight hgI hzI htI hi hj hne
  · rw [min_eq_right h.le]
    have := hcover q
    rw [add_right_comm _ (z ^ p)] at he
    exact projected_degree_gt (K := K) hq hp hd h g y t z he hg hn I hheight hgI htI hzI hj hi hne

/-- If the marked parameter has positive degree at most `p` in the
free variable, the distinguished locus is a product with that line. -/
theorem low_degree_verticality (hp : 2 ≤ p) (hpq : p < q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (e : Base K p q d k ≃ₐ[K] T[X])
    (hn : 0 < (e (marked K p q d k)).natDegree)
    (hle : (e (marked K p q d k)).natDegree ≤ p) :
    ((locusIn e).comap C).map C = locusIn e := by
  by_contra hne
  have h := nonvertical_degree p q d k hp (by omega) hc hd e hn
    (i := 1) (j := 1) (by omega) (.inl rfl) (.inl rfl) hne
  omega

/-- First-order tangency in the `z` coordinate extends the degree range
to `min (2*p) q`. -/
theorem tangent_verticality (hp : 2 ≤ p) (hpq : p < q) (hc : Nat.Coprime p q)
    (hd : 2 ≤ d) (e : Base K p q d k ≃ₐ[K] T[X])
    (hn : 0 < (e (marked K p q d k)).natDegree)
    (hle : (e (marked K p q d k)).natDegree ≤ min (2 * p) q)
    (hz : derivative (e (MvPolynomial.C (KR.z K p q d))) ∈ locusIn e) :
    ((locusIn e).comap C).map C = locusIn e := by
  by_contra hne
  have hneq : 2 * p ≠ 1 * q := by
    intro he
    have hdvd : p ∣ q := ⟨2, by omega⟩
    have := hc.eq_one_of_dvd hdvd
    omega
  have h := nonvertical_degree p q d k hp (by omega) hc hd e hn
    (i := 2) (j := 1) hneq (.inr ⟨rfl, hz⟩) (.inl rfl) hne
  omega

end KorasRussell.PolynomialCover
