module

public import ComplexityTwo.Gluing
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Generation off a divisor and gluing across it

The open condition is stated by clearing denominators. The closed
condition concerns the actual quotient homomorphism. These formulations
work without a choice of lifts from the quotient.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Gluing
open ComplexityTwo.Gluing Ideal MvPolynomial

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

/-- A surjective endomorphism of a Noetherian ring is injective.
Take a maximal kernel among all surjective endomorphisms. -/
theorem hopfian [IsNoetherianRing A] (g : A →+* A) (hg : Function.Surjective g) :
    Function.Injective g := by
  let S : Set (Ideal A) := {I | ∃ f : A →+* A, Function.Surjective f ∧ RingHom.ker f = I}
  obtain ⟨I, ⟨f, hf, rfl⟩, hmax⟩ := wellFounded_gt.has_min S ⟨_, g, hg, rfl⟩
  have hle : RingHom.ker f ≤ RingHom.ker (g.comp f) := by
    intro x h
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp h, map_zero]
  have hrev : RingHom.ker (g.comp f) ≤ RingHom.ker f :=
    Classical.byContradiction fun h => hmax _ ⟨g.comp f, hg.comp hf, rfl⟩ (lt_of_le_not_ge hle h)
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := hf y
  exact hrev (show x ∈ RingHom.ker (g.comp f) from hy)

/-- Isomorphism on the first infinitesimal quotient, i.e. the closed fibre. -/
def Closed (x : A) (f : A →+* B) : Prop := Function.Bijective (modPow f x 1)

/-- Every element occurs in the image up to multiplication by a power
of the marked element of the target. -/
def Covers (s : B) (f : A →+* B) : Prop := ∀ b, ∃ (m : ℕ) (a : A), f a = s^m * b

theorem closed_iff (x : A) (f : A →+* B) :
    Closed x f ↔ (∀ a, f x ∣ f a → x ∣ a) ∧ (∀ b, ∃ a, f x ∣ b - f a) := by
  simp only [Closed, Function.Bijective, modPow_inj_iff, modPow_surj_iff, pow_one]

theorem Closed.congr {x : A} {f g : A →+* B} (hf : Closed x f) (he : g x = f x)
    (h : ∀ a, f x ∣ f a - g a) : Closed x g := by
  rw [closed_iff] at hf ⊢
  rw [he]
  refine ⟨fun a ha => hf.1 a ?_, fun b => ?_⟩
  · simpa only [sub_add_cancel] using dvd_add (h a) ha
  · obtain ⟨a, ha⟩ := hf.2 b
    exact ⟨a, by simpa only [sub_add_sub_cancel] using dvd_add ha (h a)⟩

theorem Closed.of_surj [IsNoetherianRing A] {x : A} {f g : A →+* B}
    (hf : Closed x f) (he : g x = f x)
    (h : ∀ b, ∃ a, f x ∣ b - g a) : Closed x g := by
  have hg : Function.Surjective (modPow g x 1) := by
    rw [modPow_surj_iff, he, pow_one]
    exact h
  let e := (RingEquiv.ofBijective (modPow f x 1) hf).trans
    (Ideal.quotEquivOfEq (show span {f x ^ 1} = span {g x ^ 1} by rw [he]))
  have hi := hopfian (e.symm.toRingHom.comp (modPow g x 1)) (e.symm.surjective.comp hg)
  exact ⟨fun _ _ h' => hi (congrArg e.symm h'), hg⟩

/-- Clean passage from the open and closed conditions to an isomorphism. -/
theorem Closed.global [IsDomain A] [WfDvdMonoid A]
    {x : A} {f : A →+* B} (hf : Closed x f)
    (hx : ¬ IsUnit x) (hreg : IsLeftRegular (f x)) (ho : Covers (f x) f) :
    Function.Bijective f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    by_contra hn
    obtain ⟨m, hm⟩ := FiniteMultiplicity.of_not_isUnit hx hn
    exact hm ((modPow_inj_iff f x (m+1)).mp (lift_special_inj f x hreg hf.1 (m+1))
      a (by rw [ha]; exact dvd_zero _))
  · intro b
    obtain ⟨_, _, ha⟩ := ho b
    exact saturation f x hreg hf.1 ha

/-- Subring of elements reached upon inverting a single marked element.
The assumption `f x = s` is implicit in the use of `f x` in the definition. -/
def reached (x : A) (f : A →+* B) : Subring B where
  carrier := {b | ∃ (m : ℕ) (a : A), f a = f x ^ m * b}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  neg_mem' := by
    rintro a ⟨m, z, hz⟩
    exact ⟨m, -z, by simp only [map_neg, hz, mul_neg]⟩
  add_mem' := by
    rintro a b ⟨m, u, hu⟩ ⟨n, v, hv⟩
    refine ⟨m+n, x^n * u + x^m * v, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hu, hv, pow_add]
    ring
  mul_mem' := by
    rintro a b ⟨m, u, hu⟩ ⟨n, v, hv⟩
    exact ⟨m+n, u*v, by rw [map_mul, hu, hv, pow_add]; ring⟩

theorem reached_map (x a : A) (f : A →+* B) : f a ∈ reached x f :=
  ⟨0, a, by simp⟩

theorem reached_cancel (x : A) (f : A →+* B) (m : ℕ) (b : B)
    (h : f x ^ m * b ∈ reached x f) : b ∈ reached x f := by
  obtain ⟨n, a, ha⟩ := h
  exact ⟨n+m, a, by rw [ha, pow_add, mul_assoc]⟩

theorem Covers.comp {s : B} {f : A →+* B} {g : B →+* R}
    (hf : Covers s f) (hg : Covers (g s) g) : Covers (g s) (g.comp f) := by
  intro b
  obtain ⟨n, a, ha⟩ := hg b
  obtain ⟨m, c, hc⟩ := hf a
  exact ⟨m+n, c, by rw [RingHom.comp_apply, hc, map_mul, map_pow, ha, pow_add, mul_assoc]⟩

theorem Covers.transfer {s : B} {f : A →+* B} {g : R →+* B}
    (hf : Covers s f) {x : R} (hx : g x = s) (h : ∀ a, f a ∈ reached x g) :
    Covers s g := by
  intro b
  obtain ⟨m, a, ha⟩ := hf b
  have h' := h a
  rw [ha, ← hx] at h'
  rw [← hx]
  exact reached_cancel x g m b h'

theorem eval₂_mem {σ : Type*} {S : Subring B} (f : A →+* B) (u : σ → B)
    (hf : ∀ a, f a ∈ S) (hu : ∀ i, u i ∈ S) (p : MvPolynomial σ A) :
    eval₂Hom f u p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [eval₂Hom_C]; exact hf a
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p i hp => rw [map_mul, eval₂Hom_X']; exact S.mul_mem hp (hu i)

theorem congr_eval₂ {σ : Type*} {s : B} {f g : A →+* B} {u v : σ → B}
    (hf : ∀ a, s ∣ f a - g a) (hu : ∀ i, s ∣ u i - v i) (p : MvPolynomial σ A) :
    s ∣ eval₂Hom f u p - eval₂Hom g v p := by
  let π := Ideal.Quotient.mk (span {s})
  have he : π.comp (eval₂Hom f u) = π.comp (eval₂Hom g v) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_C, eval₂Hom_C]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hf a))
    · intro i
      rw [RingHom.comp_apply, RingHom.comp_apply, eval₂Hom_X', eval₂Hom_X']
      exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (hu i))
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (DFunLike.congr_fun he p))

end KorasRussell.Gluing
