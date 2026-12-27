module

public import KorasRussell.CyclicCovers.Curves.RationalDefinitions
public import KorasRussell.CyclicCovers.Splitting.Reduced
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Localization.Algebra

/-!
# The polynomial algebra of the generic marked fibre

Substitute the nonzero parameter and solve for y. The resulting algebra
has independent variables z,t and the stabilising variables. Evaluation at
a point of the original cylinder factors through this substitution whenever
the parameter is sent to its prescribed value.
-/

@[expose] public section

noncomputable section

open MvPolynomial IntermediateField

namespace KorasRussell.PolynomialCover.Curves

variable {K k : Type*} [Field K] [Field k] [Algebra K k] {p q d n : ℕ} {τ : k} (hτ : τ ≠ 0)

theorem substitute_marked :
    substitute p q d n K hτ (marked K p q d n) = C τ := by
  rw [marked, substitute, aevalTower_C, KR.lift_x]

theorem substitute_coordinates (i : Vars n) :
    substitute p q d n K hτ (coordinates K p q d n i) = X i := by
  rcases i with i|i
  · fin_cases i
    · change substitute p q d n K hτ (C (KR.z K p q d)) = _
      rw [substitute, aevalTower_C, KR.lift_z]
      rfl
    · change substitute p q d n K hτ (C (KR.t K p q d)) = _
      rw [substitute, aevalTower_C, KR.lift_t]
      rfl
  · change substitute p q d n K hτ (X i) = _
    rw [substitute, aevalTower_X]

variable {S : Type*} [CommRing S] [Algebra K S]

/-- At nonzero marked value, agreement on x,z,t and stabilising variables
implies agreement on the entire cylinder. -/
theorem fibre_ext {φ ψ : Base K p q d n →ₐ[K] S}
    (hu : IsUnit (φ (marked K p q d n))) (hx : φ (marked K p q d n) = ψ (marked K p q d n))
    (h : ∀ i, φ (coordinates K p q d n i) = ψ (coordinates K p q d n i)) : φ = ψ := by
  apply algHom_ext' _ (fun i ↦ h (Sum.inr i))
  let j := IsScalarTower.toAlgHom K (KR K p q d) (Base K p q d n)
  let A := φ.comp j
  let B := ψ.comp j
  change A = B
  have hx' : A (KR.x K p q d) = B (KR.x K p q d) := hx
  have hz : A (KR.z K p q d) = B (KR.z K p q d) := h (Sum.inl 0)
  have ht : A (KR.t K p q d) = B (KR.t K p q d) := h (Sum.inl 1)
  have hu' : IsUnit (A (KR.x K p q d)) := hu
  refine KR.hom_ext hx' ?_ hz ht
  have he : A (KR.x K p q d + KR.x K p q d ^ d * KR.y K p q d +
      KR.z K p q d ^ p + KR.t K p q d ^ q) =
      B (KR.x K p q d + KR.x K p q d ^ d * KR.y K p q d +
      KR.z K p q d ^ p + KR.t K p q d ^ q) := by rw [KR.rel,map_zero,map_zero]
  simp only [map_add,map_mul,map_pow,← hx',← hz,← ht,add_left_inj,add_right_inj,
    (hu'.pow d).mul_right_inj] at he
  exact he

theorem substitute_apply (ρ : k →ₐ[K] S) (φ : Base K p q d n →ₐ[K] S)
    (hx : φ (marked K p q d n) = ρ τ) (u : Base K p q d n) :
    aevalTower ρ (φ ∘ coordinates K p q d n) (substitute p q d n K hτ u) = φ u := by
  let ψ := (aevalTower ρ (φ ∘ coordinates K p q d n)).comp (substitute p q d n K hτ)
  have he : φ = ψ := by
    refine fibre_ext (by rw [hx]; exact (isUnit_iff_ne_zero.mpr hτ).map ρ) ?_ (fun i ↦ ?_)
    · rw [hx,show ψ = _ from rfl,AlgHom.comp_apply,substitute_marked,aevalTower_C]
    · rw [show ψ = _ from rfl, AlgHom.comp_apply,substitute_coordinates,aevalTower_X]
      rfl
  exact DFunLike.congr_fun he.symm u

variable {R : Type*} [Field R] [Algebra K R] {x : R}

theorem rational_fraction (b : K⟮x⟯) :
    ∃ r s : Polynomial K, Polynomial.aeval (AdjoinSimple.gen K x) s ≠ 0 ∧
      b * Polynomial.aeval (AdjoinSimple.gen K x) s = Polynomial.aeval (AdjoinSimple.gen K x) r := by
  let j := (K⟮x⟯).val
  have he (p : Polynomial K) :
      j (Polynomial.aeval (AdjoinSimple.gen K x) p) = Polynomial.aeval x p :=
    (Polynomial.aeval_algHom_apply j (AdjoinSimple.gen K x) p).symm
  obtain ⟨r,s,hs⟩ := (mem_adjoin_simple_iff K (α := x) (b : R)).mp b.property
  by_cases hn : Polynomial.aeval x s = 0
  · have hb : b = 0 := Subtype.ext (by rw [hs,hn,div_zero]; rfl)
    exact ⟨0,1,by rw [map_one];exact one_ne_zero,by rw [hb,zero_mul,map_zero]⟩
  refine ⟨r,s,fun h ↦ hn ?_, (show Function.Injective j from j.injective) ?_⟩
  · rw [← he,h,map_zero]
  · rw [map_mul,he,he]
    exact (eq_div_iff hn).mp hs

/-- Clearing an arbitrary element of the polynomial generic fibre by a
nonzero polynomial of the original marked variable. -/
theorem clear_substitute {x : R} (hx : x ≠ 0) (p q d n : ℕ)
    (P : MvPolynomial (Vars n) K⟮x⟯) :
    let τ := AdjoinSimple.gen K x
    let hτ : τ ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
    let G := substitute p q d n K hτ
    ∃ u v, IsUnit (G v) ∧ P * G v = G u := by
  let τ := AdjoinSimple.gen K x
  have hτ : τ ≠ 0 := fun h ↦ hx (congrArg Subtype.val h)
  let G := substitute p q d n K hτ
  change ∃ u v, IsUnit (G v) ∧ P * G v = G u
  induction P using MvPolynomial.induction_on with
  | C a =>
    let j := IsScalarTower.toAlgHom K K⟮x⟯ (MvPolynomial (Vars n) K⟮x⟯)
    have hG (r : Polynomial K) : G (Polynomial.aeval (marked K p q d n) r) =
        C (Polynomial.aeval τ r) := by
      change _ = j (Polynomial.aeval τ r)
      rw [← Polynomial.aeval_algHom_apply G, ← Polynomial.aeval_algHom_apply j,
        show G (marked K p q d n) = C τ from substitute_marked hτ]
      rfl
    obtain ⟨r,s,hne,he⟩ := rational_fraction a
    refine ⟨Polynomial.aeval (marked K p q d n) r, Polynomial.aeval (marked K p q d n) s,
      by rw [hG]; exact (isUnit_iff_ne_zero.mpr hne).map C, ?_⟩
    rw [hG,hG,← map_mul,he]
  | add P Q hp hq =>
    obtain ⟨u,v,hv,he⟩ := hp
    obtain ⟨w,z,hz,hf⟩ := hq
    refine ⟨u*z+w*v,v*z,by rw [map_mul]; exact hv.mul hz,?_⟩
    rw [map_mul, add_mul, ← mul_assoc, he, mul_comm (G v) (G z), ← mul_assoc,
      hf, map_add, map_mul, map_mul]
  | mul_X P i hp =>
    obtain ⟨u,v,hv,he⟩ := hp
    refine ⟨u*coordinates K p q d n i,v,hv,?_⟩
    rw [map_mul, mul_right_comm, he,
      show G (coordinates K p q d n i) = X i from substitute_coordinates hτ i]

/-- Transfer a principal kernel and the corresponding function field
through elimination of the marked coordinate. -/
theorem generic_point (φ : Base K p q d n →ₐ[K] R)
    (hx : φ (marked K p q d n) = x) (h₀ : x ≠ 0)
    (a : Base K p q d n) (hk : ∀ b, φ b = 0 ↔ a ∣ b)
    (hf : ∀ z : R, ∃ b c, φ c ≠ 0 ∧ φ c * z = φ b) :
    let τ := AdjoinSimple.gen K x
    let hτ : τ ≠ 0 := fun h ↦ h₀ (congrArg Subtype.val h)
    let G := substitute p q d n K hτ
    ∃ χ : MvPolynomial (Vars n) K⟮x⟯ →ₐ[K⟮x⟯] R,
      (∀ b, χ b = 0 ↔ G a ∣ b) ∧ (∀ z : R, ∃ b c, χ c ≠ 0 ∧ χ c * z = χ b) := by
  let τ := AdjoinSimple.gen K x
  have hτ : τ ≠ 0 := fun h ↦ h₀ (congrArg Subtype.val h)
  let G := substitute p q d n K hτ
  let χ := aeval (R := K⟮x⟯) (φ ∘ coordinates K p q d n)
  have he (u) : χ (G u) = φ u :=
    substitute_apply hτ (K⟮x⟯).val φ hx u
  refine ⟨χ,fun b ↦ ?_,fun z ↦ ?_⟩
  · obtain ⟨u,v,hv,hb⟩ := clear_substitute (K := K) h₀ p q d n b
    change χ b = 0 ↔ G a ∣ b
    constructor
    · intro hz
      change b * G v = G u at hb
      have hu : a ∣ u := (hk u).mp (by rw [← he, ← hb, map_mul, hz, zero_mul])
      have hd := _root_.map_dvd G hu
      rw [← hb] at hd
      exact hv.dvd_mul_right.mp hd
    · intro h
      have H := _root_.map_dvd χ h
      rwa [he, (hk a).mpr dvd_rfl, zero_dvd_iff] at H
  · obtain ⟨b,c,hc,hz⟩ := hf z
    exact ⟨G b,G c,by rwa [he],by rwa [he,he]⟩

end KorasRussell.PolynomialCover.Curves
