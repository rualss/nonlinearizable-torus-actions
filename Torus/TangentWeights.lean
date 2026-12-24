module

public import Torus.Orbits

/-! # The tangent characters and their divisibility invariant -/

@[expose] public section
noncomputable section
namespace Torus.Double
open TrivSqZeroExt DualNumber

variable {e d : ℕ} {R : Type} [CommRing R]

abbrev Lattice (d : ℕ) := Option (Fin d) → ℤ

/-- The order on the first block is x, t, z, u. -/
def exponents (e : ℕ) : Fin 4 → ℤ := ![6,2*e+1,-2*(e+2),-2*(4*e+5)]

def weights (e : ℕ) : Fin 4 ⊕ Fin d → Lattice d
  | .inl i => fun j => if j = none then exponents e i else 0
  | .inr i => fun j => if j = some i then 1 else 0

def character (w : Lattice d) (g : GroupT d R) : R :=
  χ g.1 (w none) * ∏ i, χ (g.2 i) (w (some i))

theorem main_char (g : GroupT d R) (i : Fin 4) :
    character (weights e (.inl i)) g = χ g.1 (exponents e i) := by
  simp [weights,character,χ]

theorem extra_char (g : GroupT d R) (i : Fin d) :
    character (weights e (.inr i)) g = g.2 i := by
  have H (j : Fin d) : χ (g.2 j) (if some j = some i then 1 else 0) =
      if j = i then (g.2 j : R) else 1 := by
    by_cases h : j = i <;> simp [h,χ]
  unfold character
  simp only [weights,H,Finset.prod_ite_eq']
  simp [χ]

def diagonal (e : ℕ) (g : GroupT d R) (v : Aff d R) : Aff d R :=
  (fun i => character (weights e (.inl i)) g * v.1 i,
   fun i => character (weights e (.inr i)) g * v.2 i)

theorem tangent_weights [Algebra ℂ R] (e : ℕ) (g : GroupT d R) (v : Aff d R) :
    act (groupMap (inlAlgHom ℂ R R) g) (infinitesimal e v) =
      infinitesimal e (diagonal e g v) := by
  have H (n : ℤ) (x : R) :
      χ (groupMap (inlAlgHom ℂ R R) g).1 n * inr x = inr (χ g.1 n * x) := by
    unfold groupMap
    rw [← χ.map]
    exact inl_mul_inr _ _
  apply Prod.ext
  · apply Double.ext
    · simp only [act,scale,infinitesimal,diagonal,main_char]; exact H _ _
    · exact mul_zero _
    · simp only [act,scale,infinitesimal,diagonal,main_char]; exact H _ _
    · simp only [act,scale,infinitesimal,diagonal,main_char]; exact H _ _
    · simp only [act,scale,infinitesimal,diagonal,main_char]; exact H _ _
  · funext i
    simp only [act,infinitesimal,diagonal,extra_char]
    exact inl_mul_inr _ _

def divisors (w : Fin 4 ⊕ Fin d → Lattice d) : Set ℕ :=
  {n | ∃ i v, w i = (n:ℤ) • v}

theorem invariant (w : Fin 4 ⊕ Fin d → Lattice d) (g : Lattice d ≃ₗ[ℤ] Lattice d)
    (s : Equiv.Perm (Fin 4 ⊕ Fin d)) : divisors (g ∘ w ∘ s) = divisors w := by
  ext n
  constructor
  · rintro ⟨i,v,h⟩
    exact ⟨s i,g.symm v,g.injective (by rw [map_smul,LinearEquiv.apply_symm_apply]; exact h)⟩
  · rintro ⟨i,v,h⟩
    exact ⟨s.symm i,g v,by simp only [Function.comp_apply,Equiv.apply_symm_apply,h,map_smul]⟩

theorem max_divisor (e d : ℕ) : IsGreatest (divisors (weights (d := d) e)) (8*e+10) := by
  constructor
  · refine ⟨.inl 3,(fun i => if i = none then -1 else 0),?_⟩
    funext i
    cases i <;> simp [weights,exponents]; ring
  · rintro n ⟨i,v,h⟩
    have H (j : Option (Fin d)) : n ∣ (weights e i j).natAbs := by
      have hh : (n:ℤ) ∣ weights e i j := ⟨v j,congrFun h j⟩
      simpa using Int.natAbs_dvd_natAbs.mpr hh
    cases i with
    | inl i =>
      have h := H none
      simp only [weights,ite_true] at h
      apply le_trans (Nat.le_of_dvd _ h)
      · fin_cases i <;> simp [exponents] <;> omega
      · fin_cases i <;> simp [exponents] <;> omega
    | inr i =>
      have h := H (some i)
      simp [weights] at h
      omega

end Torus.Double
