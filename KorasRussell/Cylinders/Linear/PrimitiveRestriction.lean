module

public import KorasRussell.Cylinders.Linear.TopDerivation
public import KorasRussell.Cylinders.Linear.SurfaceFibres

/-!
# Restriction to a prime invariant divisor

Divide a nonzero locally nilpotent derivation by the largest common
power of an invariant prime in its values. This makes its induced
derivation on the quotient nonzero.
-/

@[expose] public section
noncomputable section

open KorasRussell.LND

namespace KorasRussell.Cylinders.Linear

variable {k T : Type*} [Field k] [CharZero k] [CommRing T] [IsDomain T] [Algebra k T]
variable {D : Derivation k T T} {a b f g : T}

theorem killed_factor (hn : LocallyNilpotent D) (ha : a ≠ 0) (hd : D a = 0)
    (hf : f ∣ a) : D f = 0 := by
  obtain ⟨u, rfl⟩ := hf
  exact ((factorialClosure D hn _ _ ha).mp hd).1

omit [CharZero k] in
private theorem divide_field (hn : LocallyNilpotent D) (ha : a ≠ 0) (hfix : D a = 0)
    (hdiv : ∀ t, a ∣ D t) :
    ∃ E : Derivation k T T, LocallyNilpotent E ∧ ∀ t, D t = a * E t := by
  choose Q hQ using hdiv
  have hadd (x y : T) : Q (x+y) = Q x + Q y := by
    apply mul_left_cancel₀ ha
    rw [← hQ, map_add, hQ, hQ y, mul_add]
  have hsmul (c : k) (x : T) : Q (c • x) = c • Q x := by
    apply mul_left_cancel₀ ha
    rw [← hQ, D.map_smul, hQ, mul_smul_comm]
  let L : T →ₗ[k] T := ⟨⟨Q,hadd⟩,hsmul⟩
  have hmul (x y : T) : L (x*y) = x • L y + y • L x := by
    change Q (x*y) = x • Q y + y • Q x
    apply mul_left_cancel₀ ha
    rw [← hQ, D.leibniz, hQ, hQ x, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  let E := Derivation.mk' L hmul
  have he (t : T) : D t = a * E t := hQ t
  refine ⟨E, fun t => ?_, he⟩
  have hi (n : ℕ) : D^[n] t = a^n * E^[n] t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, D.leibniz, D.leibniz_pow,
        hfix, smul_zero, smul_zero, smul_zero, add_zero, smul_eq_mul, he,
        Function.iterate_succ_apply', pow_succ, mul_assoc]
  obtain ⟨n,h⟩ := hn t
  rw [hi] at h
  exact ⟨n, (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha)⟩

omit [CharZero k] in
private theorem primitive [UniqueFactorizationMonoid T] (hf : Prime f)
    (hn : LocallyNilpotent D) (hne : D ≠ 0) (hfix : D f = 0) :
    ∃ E : Derivation k T T, LocallyNilpotent E ∧ (∃ t, ¬ f ∣ E t) ∧
      ∀ t, D t = 0 → E t = 0 := by
  classical
  have h : ∃ n : ℕ, ∃ t, ¬ f^(n+1) ∣ D t := by
    obtain ⟨t,ht⟩ : ∃ t, D t ≠ 0 := by
      by_contra! h
      exact hne (Derivation.ext h)
    obtain ⟨n, hn⟩ := hf.finiteMultiplicity_iff_ne_zero.mpr ht
    exact ⟨n, t, hn⟩
  let m := Nat.find h
  have hd (t : T) : f^m ∣ D t := by
    by_cases hm : m = 0
    · rw [hm, pow_zero]; exact one_dvd _
    by_contra hu
    exact Nat.find_min h (show m-1 < m by omega)
      ⟨t, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]⟩
  have hz : D (f^m) = 0 := by rw [D.leibniz_pow, hfix, smul_zero, smul_zero]
  obtain ⟨E,hE,he⟩ := divide_field hn (pow_ne_zero m hf.ne_zero) hz hd
  refine ⟨E, hE, ?_, fun t ht => (mul_eq_zero.mp ((he t).symm.trans ht)).resolve_left
    (pow_ne_zero _ hf.ne_zero)⟩
  obtain ⟨t, ht⟩ := Nat.find_spec h
  refine ⟨t, ?_⟩
  rintro ⟨u, hu⟩
  exact ht ⟨u, by rw [he, hu, pow_succ, mul_assoc]⟩

omit [CharZero k] in
theorem quotient_field [UniqueFactorizationMonoid T] (hf : Prime f)
    (hn : LocallyNilpotent D) (hne : D ≠ 0) (hfix : D f = 0) :
    ∃ E : Derivation k (Surface f) (Surface f), LocallyNilpotent E ∧ E ≠ 0 ∧
      ∀ t, D t = 0 → E (reduceAt k f t) = 0 := by
  obtain ⟨U, hU, ⟨t, ht⟩, h⟩ := primitive hf hn hne hfix
  let π := reduceAt k f
  have hπ : Function.Surjective π := reduceAt_surjective f
  have hp (u : T) (hu : π u = 0) : π (U u) = 0 := by
    obtain ⟨v, rfl⟩ := reduceAt_zero.mp hu
    rw [U.leibniz, h f hfix, smul_zero, add_zero, smul_eq_mul, map_mul,
      show π f = 0 from reduceAt_zero.mpr (dvd_refl _), zero_mul]
  let E : Derivation k (Surface f) (Surface f) :=
    Derivation.liftOfSurjective hπ (d := U) hp
  have he : Function.Semiconj π U E :=
    fun u => (Derivation.liftOfSurjective_apply hπ hp u).symm
  refine ⟨E, fun u => ?_, fun h₀ => ht ?_, fun v hv => ?_⟩
  · obtain ⟨u,rfl⟩ := hπ u
    obtain ⟨n, hn⟩ := hU u
    exact ⟨n, by rw [← he.iterate_right n _, hn, map_zero]⟩
  · apply (reduceAt_zero (k := k)).mp
    change π _ = _
    rw [he _, h₀, zero_apply]
  · change E (π v) = 0
    rw [← he _, h v hv, map_zero]

variable {N : Type*} [CommRing N] [Algebra k N]
variable {ρ : Polynomial T →ₐ[k] N} {l : N}

theorem Column.surface_derivation [UniqueFactorizationMonoid T]
    (hs : Column ρ a b l f) (ha : a ≠ 0) (hg : g ∣ a)
    (hn : LocallyNilpotent D) (hne : D ≠ 0) (hfix : D a = 0) :
    ∃ E : Derivation k (Surface f) (Surface f), LocallyNilpotent E ∧ E ≠ 0 ∧
      E (reduceAt k f b) = 0 ∧ E (reduceAt k f g) = 0 := by
  have : IsDomain (Surface f) := surface_domain hs.prime
  obtain ⟨E, hE, hne', h⟩ := quotient_field hs.prime hn hne
    (killed_factor hn ha hfix hs.divides)
  refine ⟨E, hE, hne', ?_, h g (killed_factor hn ha hfix hg)⟩
  obtain ⟨v,n,m,r,s,hv,hv',he⟩ := hs.auxiliary
  have hu : D (a^n) = 0 := by rw [D.leibniz_pow, hfix, smul_zero, smul_zero]
  have hw := h v (killed_factor hn (pow_ne_zero _ ha) hu hv')
  have hz : E (reduceAt k f v ^ m) = 0 := by
    rw [E.leibniz_pow, hw, smul_zero, smul_zero]
  apply killed_factor hE (pow_ne_zero m ((reduceAt_zero (k := k)).not.mpr hv)) hz
  refine ⟨reduceAt k f s, ?_⟩
  rw [← map_pow, he, map_add, map_mul, reduceAt_zero.mpr (dvd_refl _), zero_mul,
    zero_add, map_mul]

end KorasRussell.Cylinders.Linear
