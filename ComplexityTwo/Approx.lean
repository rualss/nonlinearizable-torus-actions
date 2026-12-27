module

public import ComplexityTwo.Universal
public import ComplexityTwo.Gluing
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
The approximation of §7 in a form covering all four entries and also
the inverse matrix. The source A is allowed to be a free presentation.
The target C can be the completion of a quotient.
-/
@[expose] public section

namespace ComplexityTwo.Approx
noncomputable section
open Filter MvPolynomial Rows

variable {A C K σ : Type*} [CommRing A] [CommRing C] [CommRing K]

abbrev Loc (x : A) := Localization.Away x
abbrev inc (x : A) := algebraMap A (Loc x)
abbrev induced (f : A →+* C) (x : A) := IsLocalization.Away.map (Loc x) (Loc (f x)) f x

def Bound (x : A) (d : ℕ) (u : Loc x) := ∃ a : A, u * inc x x ^ d = inc x a
def Small (x : A) (m : ℕ) (u : Loc x) := ∃ a : A, u = inc x x ^ m * inc x a
def Dense (f : A →+* C) (x : A) := ∀ n : ℕ, ∀ c : C, ∃ a, f x ^ n ∣ c - f a

variable {x : A} {d e m : ℕ} {u v : Loc x}

theorem Bound.mono (h : Bound x d u) (hle : d ≤ e) : Bound x e u := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨a*x^k, by rw [pow_add, ← mul_assoc, ha, map_mul, map_pow]⟩

theorem Bound.add (h : Bound x d u) (k : Bound x d v) : Bound x d (u+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, by rw [add_mul, ha, hb, map_add]⟩

theorem Bound.mul (h : Bound x d u) (k : Bound x e v) : Bound x (d+e) (u*v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a*b, by rw [pow_add, map_mul, ← ha, ← hb]; ring⟩

theorem Small.add (h : Small x m u) (k : Small x m v) : Small x m (u+v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, by rw [ha, hb, map_add, mul_add]⟩

theorem Small.mul (h : Small x (m+d) u) (k : Bound x d v) : Small x m (u*v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨a*b, ?_⟩
  rw [ha, pow_add, map_mul, ← hb]
  ring

variable {f : A →+* C}

theorem induced_inc (a : A) : induced f x (inc x a) = inc (f x) (f a) :=
  IsLocalization.map_eq _ _

theorem Bound.map (h : Bound x d u) (f : A →+* C) : Bound (f x) d (induced f x u) := by
  obtain ⟨a,ha⟩ := h
  exact ⟨f a, by rw [← induced_inc, ← map_pow, ← map_mul, ha, induced_inc]⟩

def Good (f : A →+* C) (x : A) (s : ℕ → Loc x) (z : Loc (f x)) :=
  (∃ d : ℕ, ∀ k, Bound x d (s k)) ∧
  ∀ m : ℕ, ∀ᶠ k in atTop, Small (f x) m (induced f x (s k) - z)

variable {s t : ℕ → Loc x} {z w : Loc (f x)}

theorem Good.add (hs : Good f x s z) (ht : Good f x t w) :
    Good f x (fun k => s k + t k) (z+w) := by
  obtain ⟨d,hd⟩ := hs.1
  obtain ⟨e,he⟩ := ht.1
  refine ⟨⟨max d e, fun k => ((hd k).mono (le_max_left _ _)).add
    ((he k).mono (le_max_right _ _))⟩, fun m => ?_⟩
  filter_upwards [hs.2 m, ht.2 m] with k hk hl
  rw [map_add, add_sub_add_comm]
  exact hk.add hl

theorem Good.mul (hs : Good f x s z) (ht : Good f x t w) :
    Good f x (fun k => s k * t k) (z*w) := by
  obtain ⟨d,hd⟩ := hs.1
  obtain ⟨e,he⟩ := ht.1
  obtain ⟨l,hl⟩ := IsLocalization.Away.surj (f x) z
  refine ⟨⟨d+e, fun k => (hd k).mul (he k)⟩, fun m => ?_⟩
  filter_upwards [hs.2 (m+e), ht.2 (m+l)] with k hk hn
  rw [map_mul, show induced f x (s k)*induced f x (t k)-z*w =
    (induced f x (s k)-z)*induced f x (t k) + (induced f x (t k)-w)*z by ring]
  exact (hk.mul ((he k).map f)).add (hn.mul hl)

theorem good_const (f : A →+* C) (x : A) (a : Loc x) :
    Good f x (fun _ => a) (induced f x a) := by
  obtain ⟨d,hd⟩ := IsLocalization.Away.surj x a
  exact ⟨⟨d,fun _ => hd⟩, fun _ => Eventually.of_forall (fun _ =>
    ⟨0,by rw [sub_self,map_zero,mul_zero]⟩)⟩

theorem good_poly (ι : K →+* Loc x) (b : σ → Loc (f x)) (a : σ → ℕ → Loc x)
    (ha : ∀ i, Good f x (a i) (b i)) (p : MvPolynomial σ K) :
    Good f x (fun k => eval₂Hom ι (fun i => a i k) p)
      (eval₂Hom ((induced f x).comp ι) b p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval₂Hom_C, RingHom.comp_apply]; exact good_const f x _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, eval₂Hom_X']; exact hp.mul (ha i)

theorem approximate_argument (hf : Dense f x) (z : Loc (f x)) :
    ∃ a : ℕ → Loc x, Good f x a z := by
  obtain ⟨d,c,hc⟩ := IsLocalization.Away.surj (f x) z
  choose a ha using (fun k : ℕ => hf (k+d) c)
  let r : Loc x := IsLocalization.Away.invSelf x
  have hr : r * inc x x = 1 := (mul_comm _ _).trans (IsLocalization.Away.mul_invSelf x)
  let s := fun k => inc x (a k)*r^d
  have hs (k : ℕ) : s k * inc x x ^ d = inc x (a k) := by
    rw [show s k = inc x (a k)*r^d by rfl, mul_assoc, ← mul_pow, hr, one_pow, mul_one]
  refine ⟨s, ⟨d, fun k => ⟨a k, hs k⟩⟩, fun m => ?_⟩
  filter_upwards [eventually_ge_atTop m] with k hk
  obtain ⟨b,hb⟩ := dvd_trans (pow_dvd_pow (f x) (Nat.add_le_add_right hk d)) (ha k)
  refine ⟨-b, ?_⟩
  apply ((IsLocalization.Away.algebraMap_isUnit (f x) (S := Loc (f x))).pow d).mul_right_cancel
  change _ * inc (f x) (f x) ^ d = _ * inc (f x) (f x) ^ d
  have hsk := congrArg (induced f x) (hs k)
  rw [map_mul, map_pow, induced_inc, induced_inc] at hsk
  rw [sub_mul, hsk, hc]
  have hbe := congrArg (inc (f x)) hb
  rw [map_sub,map_mul,map_pow,pow_add] at hbe
  rw [map_neg]
  linear_combination -hbe

/-- Left multiplication by a fixed matrix entry may lose a fixed number of orders. -/
theorem Good.left (hs : Good f x s z) (a : Loc (f x)) (m : ℕ) :
    ∀ᶠ k in atTop, Small (f x) m (a * induced f x (s k) - a*z) := by
  obtain ⟨d,hd⟩ := IsLocalization.Away.surj (f x) a
  filter_upwards [hs.2 (m+d)] with k hk
  rw [← mul_sub, mul_comm]
  exact hk.mul hd

/-- Lemma 5, with a bound on the inverse and approximation of the whole matrix. -/
theorem matrix_approximation (hf : Dense f x) (ι : K →+* Loc x)
    (b : σ → Loc (f x)) (P : SL (MvPolynomial σ K)) (G H : SL (Loc (f x)))
    (h : G * sl (eval₂Hom ((induced f x).comp ι) b) P = H) :
    ∃ d : ℕ, ∀ m : ℕ, ∃ Q : SL (Loc x), ∀ j l : Fin 2,
      Bound x d (Q j l) ∧ Bound x d (Q⁻¹ j l) ∧
      Small (f x) m ((G * sl (induced f x) Q) j l - H j l) := by
  choose a ha using (fun i => approximate_argument hf (b i))
  let M (k : ℕ) := sl (eval₂Hom ι (fun i => a i k)) P
  let L := sl (eval₂Hom ((induced f x).comp ι) b) P
  have hM (j l : Fin 2) : Good f x (fun k => M k j l) (L j l) := good_poly ι b a ha _
  have hN (j l : Fin 2) : Good f x (fun k => (M k)⁻¹ j l) (L⁻¹ j l) := by
    simp only [M, L, ← map_inv]
    exact good_poly ι b a ha (P⁻¹ j l)
  choose d hd using (fun jl : Fin 2 × Fin 2 => (hM jl.1 jl.2).1)
  choose e he using (fun jl : Fin 2 × Fin 2 => (hN jl.1 jl.2).1)
  obtain ⟨d',hd'⟩ := (Set.finite_range d).bddAbove
  obtain ⟨e',he'⟩ := (Set.finite_range e).bddAbove
  refine ⟨max d' e', fun m => ?_⟩
  have hall : ∀ᶠ k in atTop, ∀ j l : Fin 2,
      Small (f x) m ((G * sl (induced f x) (M k)) j l - H j l) := by
    rw [eventually_all]
    intro j
    rw [eventually_all]
    intro l
    filter_upwards [(hM 0 l).left (G j 0) m, (hM 1 l).left (G j 1) m] with k h₀ h₁
    rw [← h, entry_mul, entry_mul, add_sub_add_comm]
    exact h₀.add h₁
  obtain ⟨k,hk⟩ := hall.exists
  exact ⟨M k, fun j l =>
    ⟨(hd (j,l) k).mono (le_trans (hd' (Set.mem_range_self _)) (le_max_left _ _)),
     (he (j,l) k).mono (le_trans (he' (Set.mem_range_self _)) (le_max_right _ _)), hk j l⟩⟩

/-- In particular, use the completion of a quotient of the free presentation. -/
theorem dense_completion (π : A →+* C) (hπ : Function.Surjective π) (x : A) :
    Dense ((algebraMap C (Gluing.Hat (π x))).comp π) x := by
  intro n c
  obtain ⟨a,ha⟩ := Gluing.completion_density (π x) n c
  obtain ⟨a,rfl⟩ := hπ a
  exact ⟨a,ha⟩

end
end ComplexityTwo.Approx
