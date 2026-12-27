module

public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Tactic.Ring

/-!
# Generation after clearing a denominator

We retain elements of the ambient algebra and record that one power of a
specified denominator brings each element into a given subalgebra.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Relative.Homogeneous

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

def saturation (A : Subalgebra k B) (f : B) (hf : f ∈ A) : Subalgebra k B where
  carrier := {x | ∃ n : ℕ, f^n*x ∈ A}
  algebraMap_mem' r := ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩
  add_mem' {x y} hx hy := by
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [pow_add, mul_add, mul_right_comm, mul_assoc (f^m) (f^n)]
    exact A.add_mem (A.mul_mem hm (A.pow_mem hf _)) (A.mul_mem (A.pow_mem hf _) hn)
  mul_mem' {x y} hx hy := by
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨m+n, by rw [pow_add, mul_mul_mul_comm]; exact A.mul_mem hm hn⟩

theorem le_saturation {A : Subalgebra k B} {f : B} (hf : f ∈ A) : A ≤ saturation A f hf :=
  fun _ h => ⟨0, by rw [pow_zero, one_mul]; exact h⟩

theorem saturation_le {A T : Subalgebra k B} {f : B} {hf : f ∈ A} {ht : f ∈ T}
    (h : A ≤ saturation T f ht) : saturation A f hf ≤ saturation T f ht := by
  rintro x ⟨m, hm⟩
  obtain ⟨n, hn⟩ := h hm
  exact ⟨n+m, by rwa [pow_add, mul_assoc]⟩

theorem desaturate {A : Subalgebra k B} {x f : B} {hf : f ∈ A}
    (h : ∀ a : B, f*a ∈ A → a ∈ A) (hx : x ∈ saturation A f hf) : x ∈ A := by
  obtain ⟨n, hn⟩ := hx
  induction n with
  | zero => rwa [pow_zero, one_mul] at hn
  | succ n ih =>
    rw [pow_succ', mul_assoc] at hn
    exact ih (h _ hn)

variable (k : Type*) [CommRing k] [Algebra k B]

abbrev base (u v : B) : Subalgebra k B := Algebra.adjoin k ({u,v} : Set B)
abbrev enlarged (u v w : B) : Subalgebra k B := Algebra.adjoin k ({u,v,w} : Set B)

theorem left_mem (u v : B) : u ∈ base k u v := Algebra.subset_adjoin (by simp)
theorem right_mem (u v : B) : v ∈ base k u v := Algebra.subset_adjoin (by simp)
theorem product_mem (u v : B) : u*v ∈ base k u v :=
  (base k u v).mul_mem (left_mem k u v) (right_mem k u v)

theorem base_le_enlarged (u v w : B) : base k u v ≤ enlarged k u v w :=
  Algebra.adjoin_mono (by intro x hx; simp at hx ⊢; tauto)

theorem last_mem (u v w : B) : w ∈ enlarged k u v w := Algebra.subset_adjoin (by simp)

def saturatedBase (u v : B) : Subalgebra k B := saturation _ _ (product_mem k u v)

def generatedAway (u v w : B) : Subalgebra k B :=
  saturation (enlarged k u v w) (u*v) (base_le_enlarged k u v w (product_mem k u v))

theorem base_le_saturated (u v : B) : base k u v ≤ saturatedBase k u v :=
  le_saturation _

theorem enlarged_le_generated (u v w : B) : enlarged k u v w ≤ generatedAway k u v w :=
  le_saturation _

theorem saturated_le_generated (u v w : B) : saturatedBase k u v ≤ generatedAway k u v w :=
  saturation_le ((base_le_enlarged k u v w).trans (enlarged_le_generated k u v w))

theorem mem_generated (u v w : B) : w ∈ generatedAway k u v w :=
  enlarged_le_generated k u v w (last_mem k u v w)

variable {k}

theorem enlarged_le {u v w : B} {T : Subalgebra k B}
    (h : base k u v ≤ T) (hw : w ∈ T) : enlarged k u v w ≤ T := by
  apply Algebra.adjoin_le
  intro b hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
  rcases hb with rfl | rfl | rfl
  · exact h (left_mem _ _ _)
  · exact h (right_mem _ _ _)
  · exact hw

theorem generated_le {u v w t : B} (h : w ∈ generatedAway k u v t) :
    generatedAway k u v w ≤ generatedAway k u v t :=
  saturation_le (enlarged_le ((base_le_saturated k u v).trans (saturated_le_generated k u v t)) h)

theorem generated_sub {u v w b : B} (hb : b ∈ saturatedBase k u v) :
    generatedAway k u v w ≤ generatedAway k u v (w-b) := by
  apply generated_le
  have hh := saturated_le_generated k u v (w-b) hb
  simpa only [sub_add_cancel] using
    (generatedAway k u v (w-b)).add_mem (mem_generated k u v (w-b)) hh

theorem generated_affine {u v w a b t : B} (hb : b ∈ base k u v)
    (ht : t = a*w+b) (hinv : ∃ (d : ℕ) (g : B), g ∈ base k u v ∧ a*g = (u*v)^d) :
    generatedAway k u v w ≤ generatedAway k u v t := by
  obtain ⟨d,g,hg,he⟩ := hinv
  apply generated_le
  refine ⟨d, ?_⟩
  have hh : (u*v)^d*w = g*(t-b) := by rw [← he, ht]; ring
  rw [hh]
  exact (enlarged k u v t).mul_mem (base_le_enlarged k u v t hg)
    ((enlarged k u v t).sub_mem (last_mem _ _ _ _) (base_le_enlarged k u v t hb))

theorem generated_scaled {u v w b t : B} (d : ℕ) (hb : b ∈ base k u v)
    (ht : w = (u*v)^d*t+b) : generatedAway k u v w ≤ generatedAway k u v t := by
  apply generated_le
  rw [ht]
  apply enlarged_le_generated
  exact (enlarged k u v t).add_mem ((enlarged k u v t).mul_mem
    ((enlarged k u v t).pow_mem (base_le_enlarged k u v t (product_mem _ _ _)) d)
    (last_mem _ _ _ _)) (base_le_enlarged k u v t hb)

theorem polynomial_over {u v w c : B} (h : c ∈ enlarged k u v w) :
    ∃ p : Polynomial (base k u v), Polynomial.aeval w p = c := by
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨Polynomial.C ⟨_,left_mem k _ _⟩, Polynomial.aeval_C _ _⟩
    · exact ⟨Polynomial.C ⟨_,right_mem k _ _⟩, Polynomial.aeval_C _ _⟩
    · exact ⟨Polynomial.X, Polynomial.aeval_X _⟩
  | algebraMap a =>
    exact ⟨Polynomial.C (algebraMap k (base k u v) a), Polynomial.aeval_C _ _⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,rfl⟩ := hy
    exact ⟨p+q,map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,rfl⟩ := hy
    exact ⟨p*q,map_mul _ _ _⟩

end KorasRussell.Relative.Homogeneous
