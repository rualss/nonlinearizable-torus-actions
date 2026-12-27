module

public import KorasRussell.Cylinders.Presentation

/-!
# Isomorphism of Koras–Russell cylinders with different exponents

The comparison uses a single free variable and fixes x. Each jump compares
the auxiliary triples for exponents d and e by a symmetric polynomial
change of variables. No assumption on the isomorphism classes of the
threefolds, or on their stable polynomiality, enters the proof.
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell
namespace Cylinders


variable (k : Type*) [CommRing k] (p q d e : ℕ)

/-- An isomorphism respecting the specified base coordinates. -/
def OverAxis : Prop :=
  ∃ φ : Cylinder k p q d ≃ₐ[k] Cylinder k p q e, φ (axis k p q d) = axis k p q e

variable {k p q d e}

theorem OverAxis.refl : OverAxis k p q d d := ⟨AlgEquiv.refl, rfl⟩

theorem OverAxis.symm (h : OverAxis k p q d e) : OverAxis k p q e d := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ.symm, by rw [← hφ, AlgEquiv.symm_apply_apply]⟩

theorem OverAxis.trans {j : ℕ} (h : OverAxis k p q d e) (h' : OverAxis k p q e j) :
    OverAxis k p q d j := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨φ.trans ψ, by rw [AlgEquiv.trans_apply, hφ, hψ]⟩

private theorem map_half {R : Type*} [CommRing R] (f : k →+* R)
    {u : k} (hu : 2*u = 1) : 2*f u = 1 := by
  simpa only [map_mul, map_one, map_ofNat] using congrArg f hu

private theorem map_composite {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} {g : S →+* R} {P : Point R} {Q : Point S}
    {a b v : R} {a' b' v' : S} (ha : g a' = a) (hb : g b' = b) (hv : g v' = -v)
    (hf : P.map f = step a' b' v' Q) (hg : Q.map g = step a b v P) :
    (P.map f).map g = P := by
  rw [hf, map_step, ha, hb, hv, hg, step_inv]

private theorem composite_identity [IsDomain k] {R : Type*} [CommRing R] [Algebra k R]
    (hq : 0 < q) (n : ℕ) (f : Cylinder k p q d →ₐ[k] R)
    (g : R →ₐ[k] Cylinder k p q d) {x : R}
    (hf : f (axis k p q d) = x) (hg : g x = axis k p q d)
    (h : ((triple k p q d n).map f.toRingHom).map g.toRingHom = triple k p q d n) :
    g.comp f = AlgHom.id k _ := by
  refine hom_ext (k := k) (p := p) (q := q) (d := d) (n := n)
    (R := Cylinder k p q d) (φ := g.comp f) (ψ := AlgHom.id k _) ?_ ?_ ?_
  · rw [AlgHom.comp_apply, hf]
    exact hg
  · exact axis_regular k p q d hq
  · exact h

/-- Compare d with any exponent e between d and 2d−1 in a single jump. -/
theorem jump [IsDomain k] {a b u : k} (ha : 4 * (p : k) * a = 1)
    (hb : 4 * (q : k) * b = 1) (hu : 2*u = 1) (hq : 0 < q)
    (hd : 2 ≤ d) (hle : d ≤ e) (he : e + 1 ≤ 2*d) : OverAxis k p q d e := by
  let i := algebraMap k (Cylinder k p q d)
  let j := algebraMap k (Cylinder k p q e)
  let x := axis k p q d
  let X' := axis k p q e
  let P := triple k p q d (e-d)
  let Q := triple k p q e 0
  let v := i u * x^(d-1)
  let w := j u * X'^(d-1)
  have hP : x^e ∣ relation p q d x P := by
    simpa only [Nat.add_sub_of_le hle] using dvd_triple k p q d (e-d)
  have hQ : X'^e ∣ relation p q e X' Q := dvd_triple k p q e 0
  have h₁ := (transition (map_weight i ha) (map_weight i hb) (map_half i hu)
    hd he x P).1 hP
  have h₂ := (transition (map_weight j ha) (map_weight j hb) (map_half j hu)
    hd he X' Q).2 hQ
  obtain ⟨ψ, hψ, hψQ⟩ := lift_triple k p q e 0 x (step (i a) (i b) v P) h₁
  obtain ⟨φ, hφ, hφP⟩ := lift_triple k p q d (e-d) X' (step (j a) (j b) (-w) Q)
    (by rw [Nat.add_sub_of_le hle]; exact h₂)
  have hφv : φ.toRingHom v = w := by
    change φ (algebraMap k _ u * axis k p q d ^ (d-1)) = _
    rw [map_mul, map_pow, hφ, φ.commutes]
  have hψw : ψ.toRingHom w = v := by
    change ψ (algebraMap k _ u * axis k p q e ^ (d-1)) = _
    rw [map_mul, map_pow, hψ, ψ.commutes]
  have hφi (r : k) : φ.toRingHom (i r) = j r := φ.commutes r
  have hψj (r : k) : ψ.toRingHom (j r) = i r := ψ.commutes r
  have A := map_composite (hφi a) (hφi b) (hφv.trans (neg_neg w).symm) hψQ hφP
  have B := map_composite (hψj a) (hψj b)
    ((map_neg ψ.toRingHom w).trans (congrArg Neg.neg hψw)) hφP hψQ
  have hφψ := composite_identity (k := k) (p := p) (d := e)
    (R := Cylinder k p q d) hq 0 ψ φ hψ hφ A
  have hψφ := composite_identity (k := k) (p := p) (d := d)
    (R := Cylinder k p q e) hq (e-d) φ ψ hφ hψ B
  exact ⟨AlgEquiv.ofAlgHom φ ψ hφψ hψφ, hφ⟩

private theorem from_two (k : Type*) [Field k] [CharZero k] (hp : 0 < p) (hq : 0 < q)
    (hd : 2 ≤ d) : OverAxis k p q 2 d := by
  have ha (n : ℕ) (hn : 0 < n) :
      4 * (n : k) * (4 * (n : k))⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (OfNat.ofNat_ne_zero _) (Nat.cast_ne_zero.mpr hn.ne'))
  have hu : (2 : k) * (2 : k)⁻¹ = 1 := mul_inv_cancel₀ two_ne_zero
  induction d, hd using Nat.le_induction with
  | base => exact OverAxis.refl
  | succ d hd ih => exact ih.trans (jump (ha p hp) (ha q hq) hu hq hd (by omega) (by omega))

end Cylinders

/-- One-variable cylinder isomorphism over the marked x-axis. The exponents p
and q need only be positive. The modification exponents are at least two. -/
theorem cylinderEquivExists (k : Type*) [Field k] [CharZero k]
    (p q d e : ℕ) (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e) :
    ∃ φ : Polynomial (KR k p q d) ≃ₐ[k] Polynomial (KR k p q e),
      φ (C (KR.x k p q d)) = C (KR.x k p q e) :=
  (Cylinders.from_two k hp hq hd).symm.trans (Cylinders.from_two k hp hq he)

/-- A choice of the one-cylinder equivalence constructed above. -/
def cylinderEquiv (k : Type*) [Field k] [CharZero k]
    (p q d e : ℕ) (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e) :
    Polynomial (KR k p q d) ≃ₐ[k] Polynomial (KR k p q e) :=
  (cylinderEquivExists k p q d e hp hq hd he).choose

@[simp] theorem cylinderEquiv_x (k : Type*) [Field k] [CharZero k]
    (p q d e : ℕ) (hp : 0 < p) (hq : 0 < q) (hd : 2 ≤ d) (he : 2 ≤ e) :
    cylinderEquiv k p q d e hp hq hd he (C (KR.x k p q d)) = C (KR.x k p q e) :=
  (cylinderEquivExists k p q d e hp hq hd he).choose_spec

end KorasRussell
