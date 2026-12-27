module

public import KorasRussell.Cylinders.Slopes.Anchor

/-!
# The leading form of any coordinate is independent of the free variable

The partial derivative annihilating the coordinate and a positive-weight
coordinate descends to a nonzero locally nilpotent derivation of the cone
cylinder. Its kernel is precisely the coefficient ring.
-/

public section
noncomputable section

open Polynomial
open MvPolynomial (degreeOf_lt_iff)
open KorasRussell.Bases
open KorasRussell.LND

namespace KorasRussell.Cylinders.Slopes

variable {k : Type*} [Field k] {p q d N M : ℕ}

theorem initial_field (hp : 0 < p) (hc : M*p*q < N)
    (D : Derivation k (source k p q d) (source k p q d))
    (hn : LocallyNilpotent (k := k) (B := source k p q d) D) (hne : D ≠ 0) :
    ∃ E : Derivation k (target k p q d) (target k p q d),
      LocallyNilpotent (k := k) (B := target k p q d) E ∧ E ≠ 0 ∧
      ∀ {r a b}, Form N M r a b → D a = 0 → E b = 0 := by
  let π := chart (KR.proj k p q d)
  let ρ := chart (coneProj k p q d)
  have hπ : Function.Surjective π :=
    chart_surj (π := KR.proj k p q d) (Ideal.Quotient.mkₐ_surjective _ _)
  have hρ : Function.Surjective ρ :=
    chart_surj (π := coneProj k p q d) (Ideal.Quotient.mkₐ_surjective _ _)
  have hr (a : source k p q d) :
      ∃ f, π f = a ∧ ∀ r g, Leading (pole p q d N M) r f g → g ≠ 0 → ρ g ≠ 0 := by
    obtain ⟨f,hf,he⟩ := chart_reduced (π := KR.proj k p q d) (original_reduced hp) a
    refine ⟨f,he,fun _ g hg hn => chart_nonzero hp hn ?_⟩
    exact (degreeOf_lt_iff hp).mpr fun i hi => (degreeOf_lt_iff hp).mp hf i (hg.subset hi)
  have hg : insert k (coneEquation k p q d) ≠ 0 := by
    intro he
    have hu := congrArg (MvPolynomial.finSuccEquiv k 4) he
    rw [insert_eq,map_zero,C_eq_zero] at hu
    exact cone_ne_zero hu
  obtain ⟨E,_,hE,⟨i,hi⟩,_,he⟩ := transfer hπ hρ (chart_kernel (fun _ => proj_zero))
    (chart_kernel (fun _ => cone_zero)) (leading_cylinder k d hc) hg hr hn hne
  refine ⟨E,hE,fun h => hi (by rw [h,zero_apply]),?_⟩
  rintro r a b ⟨f,g,hfg,rfl,rfl⟩
  exact he hfg

variable [CharZero k]

private theorem vertical_degree {A : Type*} [CommRing A] [IsDomain A] [Algebra k A]
    {D : Derivation k A[X] A[X]} (hne : D ≠ 0) (hc : ∀ a, D (C a) = 0)
    {F : A[X]} (hf : D F = 0) : F.natDegree = 0 := by
  have he (P : A[X]) : D P = derivative P * D X := by
    induction P using Polynomial.induction_on with
    | C c => rw [hc,derivative_C,zero_mul]
    | add f g hf hg => rw [map_add,derivative_add,hf,hg,add_mul]
    | monomial n c ih =>
      rw [pow_succ,← mul_assoc,D.leibniz,derivative_mul,derivative_X,ih,
        smul_eq_mul,smul_eq_mul]
      ring
  have hX : D X ≠ 0 := fun h =>
    hne (Derivation.ext (fun P => by rw [he,h,mul_zero,zero_apply]))
  have : HasUniqueDiv A := HasUniqueDiv.of_isTorsionFree k A
  exact derivative_eq_zero.mp ((mul_eq_zero.mp ((he F).symm.trans hf)).resolve_right hX)

theorem initial_coordinate (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d)
    (h : M*p*q < N)
    (φ : source k p q d ≃ₐ[k] MvPolynomial (Fin 4) k) {F : source k p q d}
    (hφ : φ F = MvPolynomial.X 0) {r : Weight} {G : target k p q d}
    (hf : Form N M r F G) : G.natDegree = 0 := by
  have : IsDomain (Cone k p q d) := cone_domain (by omega)
  obtain ⟨i,hi⟩ := anchor hp hd h φ
  obtain ⟨r',u,hu,hne,hdu⟩ := positive_form hp hi
  obtain ⟨D,hn,hD,h₀,h₁⟩ := two_partials (k := k) (A := source k p q d) φ i
  obtain ⟨E,hE,hE',he⟩ := initial_field (k := k) (p := p) (q := q) (d := d) (by omega) h D hn hD
  have hEu := he hu h₁
  obtain ⟨v,hv⟩ := hdu
  rw [hv] at hEu hne
  have hy : E (C (coord k p q d 1)) = 0 :=
    ((factorialClosure (k := k) (B := target k p q d) E hE _ _ hne).mp hEu).1
  rw [← hφ,φ.symm_apply_apply] at h₀
  exact vertical_degree (k := k) (A := Cone k p q d) hE'
    (cylinder_rigid hp hq hc hd hE hy) (he hf h₀)

end KorasRussell.Cylinders.Slopes
