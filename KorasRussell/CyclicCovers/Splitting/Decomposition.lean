module

public import KorasRussell.CyclicCovers.Splitting.FibreFactors

/-!
# Prime elements belonging to the vertical components

Each irreducible factor on the generic fibre determines a prime of the
factorial cover. The kernel of the component map is principal because
the complementary factors give an annihilator away from that kernel.
-/

@[expose] public section

noncomputable section

open Polynomial
open KorasRussell.Discriminant (residue)

namespace KorasRussell.PolynomialCover.Splitting

variable {T A : Type*} [CommRing T] [CommRing A]

/-- A list of distinct prime components with their exact contractions.
The final condition says their common divisibility condition is precisely
divisibility by the given scalar. -/
structure Vertical (ρ : T →+* A) (f : T) (ι : Type*) where
  elem : ι → A
  prime : ∀ i, Prime (elem i)
  distinct : ∀ i j, i ≠ j → ¬ elem i ∣ elem j
  contraction : ∀ i t, elem i ∣ ρ t ↔ f ∣ t
  detect : ∀ x, ρ f ∣ x ↔ ∀ i, elem i ∣ x

theorem prime_divisor_in_kernel [UniqueFactorizationMonoid A] {L : Type*} [CommRing L]
    [IsDomain L] (φ : A →+* L) {x : A} (hx : x ≠ 0) (hφ : φ x = 0) :
    ∃ p, Prime p ∧ p ∣ x ∧ φ p = 0 := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hx rfl).elim
  | h₂ u hu => exact ((hu.map φ).ne_zero hφ).elim
  | h₃ a p ha hp ih =>
    rw [_root_.map_mul, mul_eq_zero] at hφ
    rcases hφ with h | h
    · exact ⟨p, hp, dvd_mul_right _ _, h⟩
    · obtain ⟨q, hq, hd, he⟩ := ih ha h
      exact ⟨q, hq, dvd_mul_of_dvd_right hd _, he⟩

section Construction

variable {R : Type*} [CommRing R] [IsDomain R] {a : R} {P : R[X]}
    [UniqueFactorizationMonoid (AdjoinRoot P)]

theorem component_prime (ha : Prime a) (hd : 0 < P.natDegree) (hu : IsUnit P.leadingCoeff)
    (hs : Squarefree (P.map (residue a))) (h : components P a) :
    ∃ p : AdjoinRoot P, Prime p ∧ ∀ x, p ∣ x ↔ componentMap h x = 0 := by
  have := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  have := AdjoinRoot.isDomain_of_prime h.property.2.1.prime
  have hi := AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp hd).ne'
  obtain ⟨p, hp, hp', hz⟩ := prime_divisor_in_kernel (componentMap h)
    ((map_ne_zero_iff _ hi).mpr ha.ne_zero) ((componentMap_scalar ha h a).mpr dvd_rfl)
  refine ⟨p, hp, fun x ↦ ⟨?_, fun hx ↦ ?_⟩⟩
  · rintro ⟨y, rfl⟩
    rw [_root_.map_mul, hz, zero_mul]
  · obtain ⟨y, hy, he⟩ := component_annihilator ha hu hs h x hx
    apply (hp.dvd_or_dvd (hp'.trans he)).resolve_right
    rintro ⟨v, rfl⟩
    exact hy (by rw [_root_.map_mul, hz, zero_mul])

theorem component_decomposition (ha : Prime a) (hd : 0 < P.natDegree) (hu : IsUnit P.leadingCoeff)
    (hs : Squarefree (P.map (residue a))) :
    Nonempty (Vertical (AdjoinRoot.of P) a (components P a)) := by
  choose p hp hz using component_prime ha hd hu hs
  refine ⟨⟨p, hp, fun i j hne hdvd ↦ ?_, fun i t ↦ ?_, fun x ↦ ?_⟩⟩
  · obtain ⟨b, hb, hi⟩ := distinguish_components ha (Ne.symm hne)
    exact hi ((hz i b).mp (hdvd.trans ((hz j b).mpr hb)))
  · rw [hz, componentMap_scalar ha]
  · rw [scalar_dvd_iff_components ha hu hs x]
    exact forall_congr' fun i ↦ (hz i x).symm

end Construction

/-- Apply the decomposition over `T[w]` to a prime in `T`. -/
theorem vertical_decomposition [IsDomain T] {P : T[X][X]}
    [UniqueFactorizationMonoid (AdjoinRoot P)] {f : T}
    (hf : Prime f) (hd : 0 < P.natDegree) (hu : IsUnit P.leadingCoeff)
    (hs : Squarefree (P.map (residue (C f)))) :
    Nonempty (Vertical (algebraMap T (AdjoinRoot P)) f (components P (C f))) := by
  obtain ⟨D⟩ := component_decomposition (prime_C_iff.mpr hf) hd hu hs
  refine ⟨⟨D.elem, D.prime, D.distinct, fun i t ↦ ?_, D.detect⟩⟩
  refine (D.contraction i (C t)).trans ⟨fun h ↦ ?_, _root_.map_dvd C⟩
  simpa using _root_.map_dvd (evalRingHom 0) h

end KorasRussell.PolynomialCover.Splitting
