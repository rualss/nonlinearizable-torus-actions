module

public import KorasRussell.Transport.Variation

/-!
# Interpolation in the intermediate algebra

Modulo a power of Z, the relation for the upper-right entry recovers V
by an elementary geometric iteration. We keep the relation at Z = b
exact by multiplying the approximation by Z−b only at the end.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx Jet Quadric

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

def lowerAlgebra (k : Type*) [CommRing k] [Algebra k R] (p : Surface R) (t s : R) :=
  Algebra.adjoin k ({t,s,p.x,p.z,p.patch.v} : Set R)

def visible (k : Type*) [CommRing k] [Algebra k R] (t s a x z : R) :=
  Algebra.adjoin k ({t,s,a,x,z} : Set R)

variable {L : Subalgebra k R} {p : Surface R} {t s : R}

theorem Submodel.contains {M : Parameter k R} {N : Parameter k L} {q : Patch L}
    (H : Submodel M p.patch L N q) : Contains L p := by
  have he (f : Patch R → R) (v : L) (hv : (v:R) = f (q.map L.val.toRingHom)) :
      f p.patch ∈ L := (hv.trans (congrArg f H.eq)) ▸ v.property
  exact ⟨he Patch.x q.x rfl, he Patch.z q.z rfl, he Patch.v q.v rfl,
    he Patch.h q.h rfl, he Patch.j q.j rfl⟩

theorem Submodel.generated {M : Parameter k R} {N : Parameter k L} {q : Patch L}
    (H : Submodel M p.patch L N q)
    (U : Subalgebra k R) (ht : M.t ∈ U) (hs : M.s ∈ U) (hp : Contains U p) : L ≤ U := by
  have h := H.span.full (U.comap L.val)
    (show (N.t:R) ∈ U by rwa [H.t]) (show (N.s:R) ∈ U by rwa [H.s])
    (show (q.map L.val.toRingHom).x ∈ U by rw [H.eq]; exact hp.x)
    (show (q.map L.val.toRingHom).z ∈ U by rw [H.eq]; exact hp.z)
    (show (q.map L.val.toRingHom).v ∈ U by rw [H.eq]; exact hp.v)
    (show (q.map L.val.toRingHom).h ∈ U by rw [H.eq]; exact hp.h)
    (show (q.map L.val.toRingHom).j ∈ U by rw [H.eq]; exact hp.j)
  exact fun a ha => h ⟨a,ha⟩

theorem Contains.with_y {U : Subalgebra k R} (hx : p.x ∈ U)
    (hy : p.y ∈ U) (hz : p.z ∈ U) : Contains U p :=
  ⟨hx,hz,U.add_mem U.one_mem (U.mul_mem hx hy), U.mul_mem hz hy,
    U.mul_mem hx (U.pow_mem hy 2)⟩

theorem Submodel.pole {M : Parameter k R} {N : Parameter k L} {q : Patch L}
    (H : Submodel M p.patch L N q) (hz : p.z ∈ lowerAlgebra k p M.t M.s) :
    let U := invertAt (lowerAlgebra k p M.t M.s) p.z hz
    p.y ∈ U ∧ L ≤ U := by
  intro U
  let B := lowerAlgebra k p M.t M.s
  have hu : B ≤ U := fun a ha => ⟨0, by rw [pow_zero, one_mul]; exact ha⟩
  have hv : p.patch.v ∈ B := Algebra.subset_adjoin (by simp)
  have hy : p.y ∈ U := by
    refine ⟨2, ?_⟩
    rw [show p.z^2*p.y = p.patch.v*(1-p.patch.v) by
      rw [← p.patch.zh]
      change p.z^2*p.y = p.z*(p.z*p.y)
      ring]
    exact B.mul_mem hv (B.sub_mem B.one_mem hv)
  exact ⟨hy,H.generated U (hu (Algebra.subset_adjoin (by simp)))
    (hu (Algebra.subset_adjoin (by simp)))
    (Contains.with_y (hu (Algebra.subset_adjoin (by simp))) hy (hu hz))⟩

theorem Contains.n_entries (h : Contains L p) {A b : R} (hA : A ∈ L) (hb : b ∈ L) :
    let q := p.patch.N A b 1
    q.d ∈ L ∧ q.x ∈ L ∧ q.v ∈ L := by
  have hx : p.patch.x ∈ L := h.x
  have hz : p.patch.z ∈ L := h.z
  have hv := h.v
  have hh := h.h
  have hj := h.j
  simp only [Patch.N]
  refine ⟨?_,?_,?_⟩
  all_goals
    repeat' first
      | assumption
      | exact L.one_mem
      | exact L.natCast_mem 2
      | apply L.add_mem
      | apply L.mul_mem
      | apply L.sub_mem
      | apply L.pow_mem

/-- Recovering powers truncated at Z = 0. -/
theorem approx_v {A b bi a : R} (S U : Subalgebra k R)
    (hA : A ∈ S) (hx : p.x ∈ S) (ha : a ∈ S) (hz : p.z ∈ S) (hi : bi ∈ S)
    (hs : S ≤ U) (hv : p.patch.v ∈ U) (hb : b*bi=1)
    (he : a = A*p.x-(p.z-b)^2*p.patch.v) (n : ℕ) :
    ∃ r ∈ S, ∃ d ∈ U, p.patch.v = r+p.z^n*d := by
  let m := (A*p.x-a)*bi^2
  let g := 2*bi-p.z*bi^2
  have hm : m ∈ S := S.mul_mem (S.sub_mem (S.mul_mem hA hx) ha) (S.pow_mem hi _)
  have hg : g ∈ S := S.sub_mem (S.mul_mem (S.natCast_mem 2) hi) (S.mul_mem hz (S.pow_mem hi _))
  have he' : p.patch.v = m + p.z*g*p.patch.v := by
    unfold m g
    rw [he]
    linear_combination -(b*bi+1-2*p.z*bi)*p.patch.v*hb
  induction n with
  | zero => exact ⟨0,S.zero_mem,_,hv,by simp⟩
  | succ n ih =>
    obtain ⟨r, hr, d, hd, heq⟩ := ih
    refine ⟨_, S.add_mem hm (S.mul_mem (S.mul_mem hz hg) hr), _, U.mul_mem (hs hg) hd, ?_⟩
    rw [pow_succ]
    linear_combination he' + p.z*g*heq

theorem approx_lower {U S : Subalgebra k R} {a z : R} (hs : S ≤ U) (n : ℕ)
    (gens : Set R) (hgen : ∀ g ∈ gens, ∃ r ∈ S, ∃ d ∈ U, g = r+z^n*d)
    (ha : a ∈ Algebra.adjoin k gens) (hz : z ∈ U) :
    ∃ r ∈ S, ∃ d ∈ U, a = r+z^n*d := by
  induction ha using Algebra.adjoin_induction with
  | mem g h => exact hgen g h
  | algebraMap c => exact ⟨_,S.algebraMap_mem c,0,U.zero_mem,by simp⟩
  | add a b _ _ h₁ h₂ =>
    obtain ⟨r, hr, d, hd, rfl⟩ := h₁
    obtain ⟨s, ht, e, he, rfl⟩ := h₂
    exact ⟨_,S.add_mem hr ht,_,U.add_mem hd he,by ring⟩
  | mul a b _ _ h₁ h₂ =>
    obtain ⟨r, hr, d, hd, rfl⟩ := h₁
    obtain ⟨s, ht, e, he, rfl⟩ := h₂
    exact ⟨_, S.mul_mem hr ht, _, U.add_mem (U.mul_mem (hs hr) he)
      (U.mul_mem hd (U.add_mem (hs ht) (U.mul_mem (U.pow_mem hz n) he))), by ring⟩

end KorasRussell.Stable
