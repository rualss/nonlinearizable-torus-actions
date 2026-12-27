module

public import KorasRussell.Cylinders.Slopes.Vanishing

/-!
# The unperturbed pole test

For coefficients in the Derksen algebra the initial form at weight zero
still has the original residue on the cusp. A proposed affine coordinate
with such a constant term must therefore have slope divisible by x.
-/

public section
noncomputable section

open Polynomial
open KorasRussell.Bases
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Slopes

variable {k : Type*} [Field k] {p q d : ℕ}

private theorem compare_cone {R : Type*} [CommRing R] [Algebra k R]
    (ρ : KR k p q d →ₐ[k] R) (hx : ρ (KR.x k p q d) = 0) :
    ∃ κ : Cone k p q d →ₐ[k] R, ∀ i, κ (coord k p q d i) = ρ (KR.proj k p q d (MvPolynomial.X i)) := by
  let ψ := ρ.comp (KR.proj k p q d)
  have he : ψ (coneEquation k p q d) = 0 := by
    have hu : ψ (equation k p q d) = 0 := (congrArg ρ (show
        KR.proj k p q d (equation k p q d) = 0 from proj_zero.mpr (dvd_refl _))).trans (map_zero ρ)
    rw [equation_split,map_add,show ψ (MvPolynomial.X 0) = 0 from hx,zero_add] at hu
    exact hu
  let I := Ideal.span {coneEquation k p q d}
  have hh (t : Ambient k) (ht : t ∈ I) : ψ t = 0 := by
    obtain ⟨v,rfl⟩ := Ideal.mem_span_singleton.mp ht
    rw [map_mul,he,zero_mul]
  exact ⟨Ideal.Quotient.liftₐ I ψ hh,fun _ => rfl⟩

private theorem residue_form {R : Type*} [CommRing R] [Algebra k R]
    (ρ : KR k p q d →ₐ[k] R) (hx : ρ (KR.x k p q d) = 0) {a : KR k p q d}
    (ha : a ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d})
    {κ : Cone k p q d →ₐ[k] R} (hκ : ∀ i, κ (coord k p q d i) =
      ρ (KR.proj k p q d (MvPolynomial.X i))) :
    ∃ v, Form 1 0 0 (C a) (C v) ∧ κ v = ρ a := by
  induction ha using Algebra.adjoin_induction with
  | mem t h =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · have he := (Form.generator (k := k) (p := p) (q := q) (d := d) (N := 1) (M := 0) 0).weaken
        (by simp [pole,Prod.Lex.lt_iff] : pole p q d 1 0 (Fin.succ 0) < 0)
      exact ⟨0,by rw [map_zero]; exact he,(map_zero κ).trans hx.symm⟩
    · have he := Form.generator (k := k) (p := p) (q := q) (d := d) (N := 1) (M := 0) 2
      rw [show pole p q d 1 0 (Fin.succ 2) = 0 by apply ofLex.injective; simp [pole]] at he
      exact ⟨_,he,hκ _⟩
    · have he := Form.generator (k := k) (p := p) (q := q) (d := d) (N := 1) (M := 0) 3
      rw [show pole p q d 1 0 (Fin.succ 3) = 0 by apply ofLex.injective; simp [pole]] at he
      exact ⟨_,he,hκ _⟩
  | algebraMap c =>
    exact ⟨algebraMap k _ c,Form.scalar c,(κ.commutes _).trans (ρ.commutes _).symm⟩
  | add a b _ _ h h' =>
    obtain ⟨u,hu,hu'⟩ := h
    obtain ⟨v,hv,hv'⟩ := h'
    exact ⟨u+v,by rw [map_add,map_add]; exact hu.add hv,by rw [map_add,map_add,hu',hv']⟩
  | mul a b _ _ h h' =>
    obtain ⟨u,hu,hu'⟩ := h
    obtain ⟨v,hv,hv'⟩ := h'
    exact ⟨u*v,by rw [map_mul,map_mul]; simpa only [zero_add] using hu.mul hv,
      by rw [map_mul,map_mul,hu',hv']⟩

theorem pole_slope [CharZero k] [IsAlgClosed k]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    {a b : KR k p q d} (ha : a ≠ 0)
    (φ : source k p q d ≃ₐ[k] MvPolynomial (Fin 4) k)
    (he : φ (C b + X*C a) = MvPolynomial.X 0)
    (hb : b ∈ Algebra.adjoin k {KR.x k p q d, KR.z k p q d, KR.t k p q d}) :
    KR.x k p q d ∣ a := by
  have : IsDomain (Cone k p q d) := cone_domain (by omega)
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < q by omega)
  have hs := special_fibre (show 0 < d by omega) hε hp hq hc
  let ρ := specialMap p (show 0 < d by omega) hε
  have hx : ρ (KR.x k p q d) = 0 := (hs.kernel _).mpr (dvd_refl _)
  obtain ⟨κ,hκ⟩ := compare_cone ρ hx
  obtain ⟨v,hv,_⟩ := residue_form ρ hx hb hκ
  obtain ⟨u,hu,hu'⟩ := residue_form ρ hx (slope_in_base hp hq hc hd ha φ he) hκ
  have h₀ := Form.variable_s.mul hu
  rw [zero_add] at h₀
  have hdeg := initial_coordinate hp hq hc hd (by simp) φ he (hv.add h₀)
  have hzero : u = 0 := by
    by_contra hn
    rw [add_comm,mul_comm (X : Polynomial (Cone k p q d)) (C u),natDegree_linear hn] at hdeg
    exact one_ne_zero hdeg
  exact (hs.kernel _).mp (hu'.symm.trans (by rw [hzero,map_zero]))

end KorasRussell.Cylinders.Slopes
