module

public import KorasRussell.Transport.Transition
public import KorasRussell.Cylinders.Bases.Nonpolynomial
public import Mathlib.Basic.Complex.Basic

/-!
# Two stabilizations for the odd-exponent family

The comparison over the parameter line fixes the three named functions
modulo the parameter. Changing the modification exponent instead uses
the one-variable cylinder comparison over the x-line. Only the resulting
absolute equivalences are asserted for arbitrary modification exponents.
-/

@[expose] public section
noncomputable section

namespace KorasRussell
open MvPolynomial Stable

variable (k : Type*) [Field k] [CharZero k]

/-- Comparison over the line, written with an explicit marking and
a separate congruence for each of the three base coordinates. -/
theorem oddDoubleCylinder (q : ℕ) (hq : Odd q) :
    ∃ e : MvPolynomial (Fin 2) (KR k 2 1 2) ≃ₐ[k] MvPolynomial (Fin 2) (KR k 2 q 2),
      e (C (KR.t k 2 1 2)) = C (KR.t k 2 q 2) ∧
      C (KR.t k 2 q 2) ∣ e (C (KR.x k 2 1 2)) - C (KR.x k 2 q 2) ∧
      C (KR.t k 2 q 2) ∣ e (C (KR.y k 2 1 2)) - C (KR.y k 2 q 2) ∧
      C (KR.t k 2 q 2) ∣ e (C (KR.z k 2 1 2)) - C (KR.z k 2 q 2) := by
  obtain ⟨e,he,h⟩ := odd_step k q hq
  exact ⟨e,he,h 0,h 1,h 2⟩

/-- The same equivalence as an equivalence of polynomial-line algebras. -/
theorem oddDoubleOverLine (q : ℕ) (hq : Odd q) :
    letI := lineAlgebra k (t k 1)
    letI := lineAlgebra k (t k q)
    ∃ e : Double k 1 ≃ₐ[Polynomial k] Double k q,
      e (t k 1) = t k q ∧ ∀ i, t k q ∣ e (xyz k 1 i) - xyz k q i := by
  obtain ⟨e,he,h⟩ := odd_step k q hq
  let E := overLine (t k 1) (t k q) e he
  exact ⟨E,he,h⟩

/-- A comparison over the punctured line for every pair of odd exponents,
with an integral lift preserving the three marked reductions. -/
theorem puncturedComparison (j n : ℕ) (hj : Odd j) (hn : Odd n) :
    ∃ (f : Double k j →ₐ[k] Double k n)
      (g : Localization.Away (t k j) ≃ₐ[k] Localization.Away (t k n)),
      Marked f ∧ ∀ a : Double k j,
        g (algebraMap (Double k j) _ a) = algebraMap (Double k n) _ (f a) := by
  obtain ⟨u, hu, hu'⟩ := odd_step k j hj
  obtain ⟨v, hv, hv'⟩ := odd_step k n hn
  change u (t k 1) = t k j at hu
  change v (t k 1) = t k n at hv
  let f := u.symm.trans v
  have ht : f (t k j) = t k n := by
    rw [show f = _ from rfl, AlgEquiv.trans_apply, ← hu, u.symm_apply_apply, hv]
  have h : Submonoid.map f (Submonoid.powers (t k j)) = Submonoid.powers (t k n) := by
    rw [Submonoid.map_powers, ht]
  let g := IsLocalization.algEquivOfAlgEquiv (Localization.Away (t k j))
    (Localization.Away (t k n)) f h
  refine ⟨f.toAlgHom, g, ⟨ht,?_⟩, fun a => IsLocalization.algEquivOfAlgEquiv_eq h a⟩
  intro i
  have he := map_dvd f (hu' i)
  rw [ht,map_sub,show f (u.toAlgHom (xyz k 1 i)) = v (xyz k 1 i) from
    congrArg v (u.symm_apply_apply _)] at he
  exact Gluing.dvd_sub_trans (dvd_sub_comm.mp he) (hv' i)

/-- The odd family becomes a polynomial algebra after two stabilizations. -/
theorem oddPolynomial (q d : ℕ) (hq : Odd q) (hd : 2 ≤ d) :
    Nonempty (MvPolynomial (Fin 2) (KR k 2 q d) ≃ₐ[k] MvPolynomial (Fin 5) k) :=
  (polynomialAt_iff k 2 q 2 d (by decide) hq.pos (by decide) hd 2 (by decide)).mp
    (odd_step k q hq).polynomial

/-- The coordinate-ring assertion for the classical Russell cubic. -/
theorem russellCubic :
    Nonempty (MvPolynomial (Fin 2) (KR ℂ 2 3 2) ≃ₐ[ℂ] MvPolynomial (Fin 5) ℂ) :=
  oddPolynomial ℂ 3 2 (by decide) (by decide)

/-- Every higher stabilization is polynomial in the expected number of variables. -/
theorem oddPolynomialHigher (q d m : ℕ) (hq : Odd q) (hd : 2 ≤ d) (hm : 2 ≤ m) :
    Nonempty (MvPolynomial (Fin m) (KR k 2 q d) ≃ₐ[k] MvPolynomial (Fin (m+3)) k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact polynomialAt_add (k := k) (A := KR k 2 q d) (m := 2) (oddPolynomial k q d hq hd) n

/-- Every cleared transition constructed above is an isomorphism on
the punctured line. For injectivity, compare a surjective endomorphism
of a Noetherian ring using the now-established global presentation. -/
theorem localizedTransition (j n : ℕ) (hj : Odd j) (hn : Odd n)
    (f : Double k j →ₐ[k] Double k n) (hf : f (t k j) = t k n)
    (hgen : Gluing.Covers (t k n) f.toRingHom) :
    ∃ g : Localization.Away (t k j) ≃ₐ[k] Localization.Away (t k n),
      ∀ a : Double k j, g (algebraMap (Double k j) _ a) = algebraMap (Double k n) _ (f a) := by
  let S := Localization.Away (t k j)
  let T := Localization.Away (t k n)
  have : IsLocalization.Away (f (t k j)) T := by rw [hf]; infer_instance
  let g := IsLocalization.Away.mapₐ S T f (t k j)
  have hs : Function.Surjective g := by
    change Function.Surjective (IsLocalization.Away.map S T f.toRingHom (t k j))
    rw [IsLocalization.Away.map_surjective_iff]
    intro a
    obtain ⟨m,b,he⟩ := hgen a
    exact ⟨b,m,by rw [show f.toRingHom (t k j) = t k n from hf]; exact he⟩
  have := IsLocalization.isNoetherianRing (Submonoid.powers (t k j)) S inferInstance
  obtain ⟨_, e, -, -⟩ := puncturedComparison k j n hj hn
  have hi := Gluing.hopfian (e.symm.toRingEquiv.toRingHom.comp g.toRingHom)
    (e.symm.surjective.comp hs)
  refine ⟨AlgEquiv.ofBijective g ⟨fun _ _ h => hi (congrArg e.symm h),hs⟩, ?_⟩
  intro a
  change IsLocalization.Away.map S T f.toRingHom (t k j) (algebraMap _ _ a) = _
  rw [IsLocalization.Away.map, IsLocalization.map_eq]
  rfl

/-- The common least stabilization is either one or two. The theorem
does not choose between these two cases. -/
theorem stabilizationThreshold (q : ℕ) (hq : Odd q) (hq' : 3 ≤ q) :
    ∃ r : ℕ, (r = 1 ∨ r = 2) ∧ ∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
      (Nonempty (MvPolynomial (Fin m) (KR k 2 q d) ≃ₐ[k] MvPolynomial (Fin (m+3)) k)
        ↔ r ≤ m) := by
  have h₀ (d : ℕ) (hd : 2 ≤ d) := notPolynomialAtZero k 2 q d (by decide)
    (by omega) (Nat.coprime_two_left.mpr hq) hd
  by_cases h : PolynomialAt k (KR k 2 q 2) 1
  · refine ⟨1, Or.inl rfl, fun d hd m => ⟨?_, ?_⟩⟩
    · intro hm
      by_contra hle
      have : m = 0 := by omega
      subst m
      exact h₀ d hd hm
    · intro hm
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hm
      have h₁ := (polynomialAt_iff k 2 q 2 d (by decide) hq.pos (by decide) hd 1 (by decide)).mp h
      exact polynomialAt_add h₁ l
  · refine ⟨2, Or.inr rfl, fun d hd m =>
      ⟨?_, fun hm => oddPolynomialHigher k q d m hq hd hm⟩⟩
    intro hm
    by_contra hle
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · exact h₀ d hd hm
    · exact h ((polynomialAt_iff k 2 q 2 d (by decide) hq.pos (by decide) hd 1 (by decide)).mpr hm)

end KorasRussell
