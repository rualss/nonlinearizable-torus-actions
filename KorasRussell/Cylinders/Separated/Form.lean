module

public import KorasRussell.Cylinders.Separated.Correspondence
public import KorasRussell.Cylinders.Linear.Clearing

/-!
# Separated expressions and the coefficient algebra

P can have coefficients in T in these calculations. On the fibre
aw+b=0 with w replaced by P, powers of a clear every polynomial in P.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

variable {k T N : Type*} [Field k] [CommRing T] [CommRing N] [Algebra k T] [Algebra k N]

def form (a b : T) (P : T[X]) : T[X] := C a * P + C b

def ParamImage (ρ : T[X] →ₐ[k] N) (P : T[X]) (u : N) : Prop :=
  ∃ G : T[X], InParameter P G ∧ ρ G = u

variable {a b : T} {P F G : T[X]} {ρ : T[X] →ₐ[k] N} {u v : N}

theorem InParameter.mul (hf : InParameter P F) (hg : InParameter P G) :
    InParameter P (F*G) := by
  obtain ⟨A,rfl⟩ := hf
  obtain ⟨B,rfl⟩ := hg
  exact ⟨A*B, mul_comp A B P⟩

theorem InParameter.constant (P : T[X]) (t : T) : InParameter P (C t) := ⟨C t, C_comp⟩

theorem ParamImage.mul (h : ParamImage ρ P u) (h' : ParamImage ρ P v) :
    ParamImage ρ P (u*v) := by
  obtain ⟨F,hF,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := h'
  exact ⟨F*G,hF.mul hG,map_mul _ _ _⟩

theorem ParamImage.pow (h : ParamImage ρ P u) (n : ℕ) : ParamImage ρ P (u^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨C 1, InParameter.constant _ _, by rw [map_one, map_one]⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem ParamImage.scalar (ρ : T[X] →ₐ[k] N) (P : T[X]) (c : k) :
    ParamImage ρ P (algebraMap k N c) :=
  ⟨C (algebraMap k T c), InParameter.constant _ _, ρ.commutes c⟩

theorem degree_form [IsDomain T] (ha : a ≠ 0) (b : T) (P : T[X]) :
    (form a b P).natDegree = P.natDegree := by rw [form, natDegree_add_C, natDegree_C_mul ha]

theorem form_sub (a b : T) (P : T[X]) (α : k) :
    form a b P - algebraMap k T[X] α = form a (b - algebraMap k T α) P := by
  rw [form, form, Polynomial.algebraMap_apply, map_sub, add_sub_assoc]

theorem coeff_injective [IsDomain T] (hp : 0 < P.natDegree) (ha : a ≠ 0)
    (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F) : Function.Injective (coeffMap ρ) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  change ρ (C t) = 0 at ht
  by_contra hn
  have he := natDegree_le_of_dvd ((h _).mp ht) (C_ne_zero.mpr hn)
  rw [degree_form ha, natDegree_C] at he
  exact hp.not_ge he

theorem coefficient_relation (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F) :
    coeffMap ρ a * ρ P = coeffMap ρ (-b) := by
  have he := (h _).mpr (dvd_refl _)
  rw [form, map_add, map_mul, add_eq_zero_iff_eq_neg] at he
  rw [map_neg]
  exact he

theorem clear_parameter (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F) (hg : InParameter P G) :
    ∃ (m : ℕ) (u : T), coeffMap ρ a ^ m * ρ G = coeffMap ρ u := by
  obtain ⟨H,rfl⟩ := hg
  induction H using Polynomial.induction_on with
  | C c => exact ⟨0,c,by rw [pow_zero, one_mul, C_comp, coeffMap_apply]⟩
  | add g g' hg hg' =>
    obtain ⟨n, u, hu⟩ := hg
    obtain ⟨m, v, hv⟩ := hg'
    refine ⟨n+m, a^m*u + a^n*v, ?_⟩
    rw [add_comp, map_add, pow_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hu, ← hv]
    ring
  | monomial n c ih =>
    obtain ⟨m,u,hu⟩ := ih
    refine ⟨m+1, u * (-b), ?_⟩
    rw [pow_succ, pow_succ, ← mul_assoc (C c), mul_comp, X_comp, map_mul ρ,
      mul_mul_mul_comm, hu, coefficient_relation h, map_mul]

theorem coeff_divides_constant {f : T} (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F)
    (hf : f ∣ a) : coeffMap ρ f ∣ coeffMap ρ b := by
  have hu := dvd_mul_of_dvd_left (_root_.map_dvd (coeffMap ρ) hf) (ρ P)
  rwa [coefficient_relation h, map_neg, dvd_neg] at hu

theorem descend_constant (h : ∀ F, ρ F = 0 ↔ form a b P ∣ F) (hP : P.eval 0 = 0)
    {r t : T} (ht : coeffMap ρ r = coeffMap ρ t * ρ G) :
    ∃ u v : T, r = t*u + b*v := by
  have hz : ρ (C r - C t * G) = 0 := by
    rw [map_sub, map_mul, sub_eq_zero]
    exact ht
  obtain ⟨H, hH⟩ := (h _).mp hz
  have hv := congrArg (eval 0) hH
  rw [form, eval_sub, eval_C, eval_mul, eval_C, eval_mul, eval_add, eval_mul,
    eval_C, hP, mul_zero, zero_add, eval_C] at hv
  exact ⟨eval 0 G, eval 0 H, sub_eq_iff_eq_add'.mp hv⟩

end KorasRussell.Cylinders.Separated
