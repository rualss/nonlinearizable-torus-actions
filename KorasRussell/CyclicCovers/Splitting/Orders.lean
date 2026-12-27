module

public import KorasRussell.CyclicCovers.Splitting.Decomposition
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # Orders along prime components -/

@[expose] public section

noncomputable section

namespace KorasRussell.PolynomialCover.Splitting

variable {T A ι : Type*} [CommRing T] [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] {ρ : T →+* A}

theorem order_prod {p : A} (hp : Prime p) (s : Finset ι) (u : ι → A)
    (hu : ∀ i, u i ≠ 0) (n : ι → ℕ) :
    multiplicity p (∏ i ∈ s, u i ^ n i) = ∑ i ∈ s, n i * multiplicity p (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [multiplicity_eq_zero_of_not_dvd (mt isUnit_of_dvd_one hp.not_isUnit)]
  | @insert i t hi ih =>
    have hn : (∏ j ∈ t, u j ^ n j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hu j)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      multiplicity_mul hp (.of_prime_left hp (mul_ne_zero (pow_ne_zero _ (hu i)) hn)),
      multiplicity_pow hp, ih]

variable [IsDomain T] [UniqueFactorizationMonoid T]

/-- Every reduced prime component sees a scalar with exactly its order
at the corresponding prime of the coefficient ring. -/
theorem order_scalar {f : T} (hf : Prime f) (hi : Function.Injective ρ)
    (hs : Squarefree (ρ f)) {p : A} (hp : Prime p) (hk : ∀ a, p ∣ ρ a ↔ f ∣ a)
    {c : T} (hc : c ≠ 0) :
    multiplicity p (ρ c) = multiplicity f c := by
  have hn := (map_ne_zero_iff ρ hi).mpr hf.ne_zero
  have hm : multiplicity p (ρ f) = 1 := by
    rw [(FiniteMultiplicity.of_prime_left hp hn).multiplicity_eq_iff, pow_one]
    exact ⟨(hk _).mpr dvd_rfl, fun h ↦ hp.not_isUnit (hs _ (by simpa [pow_two] using h))⟩
  have hc' := (map_ne_zero_iff ρ hi).mpr hc
  obtain ⟨n, a, hn', he⟩ := WfDvdMonoid.max_power_factor hc hf.irreducible
  have hc1 : ρ f ^ n * ρ a ≠ 0 := by rwa [← map_pow, ← map_mul, ← he]
  have hc2 : f ^ n * a ≠ 0 := by rwa [← he]
  rw [he, map_mul, map_pow, multiplicity_mul hp (.of_prime_left hp hc1),
    multiplicity_mul hf (.of_prime_left hf hc2), multiplicity_pow hp, hm,
    multiplicity_pow hf, hf.irreducible.multiplicity_self, multiplicity_eq_zero_of_not_dvd hn',
    multiplicity_eq_zero_of_not_dvd (mt (hk a).mp hn')]

section Family

variable {β : ι → Type*} {f : ι → T} (D : ∀ i, Vertical ρ (f i) (β i))

/-- The non-reference components of a family of vertical primes. -/
abbrev Excess (β : ι → Type*) (b : ∀ i, β i) := Σ i, {j : β i // j ≠ b i}

variable (b : ∀ i, β i)

omit [IsDomain T] [UniqueFactorizationMonoid T] [IsDomain A] [UniqueFactorizationMonoid A] in
theorem card_excess [Fintype ι] [∀ i, Finite (β i)] :
    Nat.card (Excess β b) = ∑ i, (Nat.card (β i) - 1) := by
  classical
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  let := Fintype.ofFinite (β i)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· = b i)]
  simp

/-- Prime defining a non-reference component upstairs. -/
def component (j : Excess β b) : A := (D j.1).elem j.2.val

/-- Prime defining the omitted component over the same base divisor. -/
def reference (j : Excess β b) : A := (D j.1).elem (b j.1)

omit [UniqueFactorizationMonoid T] [IsDomain A] [UniqueFactorizationMonoid A] in
theorem different_fibres (hp : ∀ i, Prime (f i))
    (hf : ∀ i j, i ≠ j → ¬Associated (f i) (f j))
    {i j : ι} (h : i ≠ j) (u : β i) (v : β j) :
    ¬ (D i).elem u ∣ (D j).elem v := by
  intro hd
  have hdiv := ((D i).contraction u (f j)).mp
    (hd.trans (((D j).contraction v _).mpr dvd_rfl))
  exact hf i j h ((hp i).associated_of_dvd (hp j) hdiv)

omit [UniqueFactorizationMonoid T] [IsDomain A] [UniqueFactorizationMonoid A] in
theorem different_components (hp : ∀ i, Prime (f i))
    (hf : ∀ i j, i ≠ j → ¬Associated (f i) (f j))
    {u v : Excess β b} (h : u ≠ v) : ¬component D b u ∣ component D b v := by
  obtain ⟨i,u⟩ := u
  obtain ⟨j,v⟩ := v
  by_cases he : i = j
  · subst j
    exact (D i).distinct _ _ (fun h' ↦ h (by rw [show u = v from Subtype.ext h']))
  · exact different_fibres D hp hf he _ _

omit [UniqueFactorizationMonoid T] [IsDomain A] [UniqueFactorizationMonoid A] in
theorem omitted_component (hp : ∀ i, Prime (f i))
    (hf : ∀ i j, i ≠ j → ¬Associated (f i) (f j))
    (u v : Excess β b) : ¬reference D b u ∣ component D b v := by
  obtain ⟨i,u⟩ := u
  obtain ⟨j,v⟩ := v
  by_cases he : i = j
  · subst j
    exact (D i).distinct _ _ (Ne.symm v.property)
  · exact different_fibres D hp hf he _ _

variable [Fintype (Excess β b)]

/-- The order difference isolates the exponent of a single factor. -/
theorem order_difference (hp : ∀ i, Prime (f i))
    (hf : ∀ i j, i ≠ j → ¬Associated (f i) (f j))
    (hi : Function.Injective ρ) (hs : ∀ i, Squarefree (ρ (f i)))
    (c : T) (hc : c ≠ 0) (n : Excess β b → ℕ) (u : Excess β b) :
    multiplicity (component D b u) (ρ c * ∏ j, component D b j ^ n j) =
      multiplicity (reference D b u) (ρ c * ∏ j, component D b j ^ n j) + n u := by
  have hn : ∀ j, component D b j ≠ 0 := fun j ↦ ((D j.1).prime j.2.val).ne_zero
  have hne := mul_ne_zero ((map_ne_zero_iff ρ hi).mpr hc)
    (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero (n j) (hn j)) :
      (∏ j, component D b j ^ n j) ≠ 0)
  have h1 : Prime (component D b u) := (D u.1).prime _
  have h2 : Prime (reference D b u) := (D u.1).prime _
  rw [multiplicity_mul h1 (.of_prime_left h1 hne), multiplicity_mul h2 (.of_prime_left h2 hne),
    order_scalar (hp u.1) hi (hs u.1) h1 ((D u.1).contraction u.2.val) hc,
    order_scalar (hp u.1) hi (hs u.1) h2 ((D u.1).contraction (b u.1)) hc,
    order_prod h1 _ _ hn, order_prod h2 _ _ hn]
  have hz : ∀ j, multiplicity (reference D b u) (component D b j) = 0 :=
    fun j ↦ multiplicity_eq_zero_of_not_dvd (omitted_component D b hp hf u j)
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp [hz, h1.irreducible.multiplicity_self]
  · intro j _ hj
    rw [multiplicity_eq_zero_of_not_dvd (different_components D b hp hf (Ne.symm hj)), mul_zero]

end Family
end KorasRussell.PolynomialCover.Splitting
