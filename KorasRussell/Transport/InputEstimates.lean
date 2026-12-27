module

public import KorasRussell.Transport.InputAlgebra

/-!
# Integral estimates at the input

On the conductor quotient the observed ratio Z/b is integral, although
b has positive order. The proof cancels its apparent pole one order at
a time and works without any reducedness assumption.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx

variable {k R Q : Type*} [CommRing k] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q]

theorem cancel_integral (B : Subalgebra k Q) {t a z : Q} (ht : t ∈ B) (ha : a ∈ B)
    (h : (1+t*a)*z ∈ B) (n : ℕ) (hn : t^n*z ∈ B) : z ∈ B := by
  induction n with
  | zero => simpa using hn
  | succ n ih =>
    apply ih
    have e : t^n*z = t^n*((1+t*a)*z) - a*(t^(n+1)*z) := by rw [pow_succ]; ring
    rw [e]
    exact B.sub_mem (B.mul_mem (B.pow_mem ht n) h) (B.mul_mem ha hn)

theorem input_errors (B : Subalgebra k Q) {t v w H a b i j : Q}
    (hv : v ∈ B) (hw : w ∈ B) (hH : H ∈ B) (ha : a ∈ B) (hb : b ∈ B)
    (hi : i ∈ B) (hj : j ∈ B) (hi' : 2*i=1) (hj' : 3*j=1)
    (h : (1+t*a)*w = 2*v+(t*b)*H) (h' : (t*b*w)*H = v*(1-v)) :
    (∃ e ∈ B, w*i-v = t*e) ∧
    (∃ d ∈ B, 1-(-1+w*j)*(2*1*v+ -(1+2*w)) = t*d) := by
  let c := b*H-a*w
  have hc : c ∈ B := B.sub_mem (B.mul_mem hb hH) (B.mul_mem ha hw)
  have he : w-2*v = t*c := by unfold c; linear_combination h
  constructor
  · exact ⟨_, B.mul_mem hc hi, by linear_combination i*he + v*hi'⟩
  · refine ⟨c*(-2+j+2*j*(w+v))-4*j*b*w*H, ?_, ?_⟩
    · repeat' first
        | assumption
        | exact B.natCast_mem 2
        | exact B.natCast_mem 4
        | apply B.add_mem
        | apply B.mul_mem
        | apply B.sub_mem
        | apply B.neg_mem
    · linear_combination (-2+j+2*j*(w+v))*he + 4*j*h' + 2*v*hj'

theorem newton_base [TopologicalSpace R] {M : Parameter k R} (hM : M.Compatible)
    (π : R →ₐ[k] Q) (hπ : Function.Surjective π)
    {S : Subalgebra k R} (hS : IsClosed (S : Set R))
    (hk : ∀ r, π r = 0 → r ∈ S)
    {a b c v l w : R} (hp : π a * π v ^ 2 + π b * π v + π c = 0)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hl : l ∈ S) (hw : w ∈ S)
    (he : ∃ e ∈ M.O.map π, π (w-v) = π M.t*e)
    (hd : ∃ d ∈ M.O.map π, π (1-l*(2*a*v+b)) = π M.t*d)
    (hf : π (a*l) ∈ M.O.map π) : v ∈ S := by
  let B := M.O.map π
  let T : Subalgebra B Q := ⊥
  have hi {x : Q} (h : x ∈ B) : x ∈ T := T.algebraMap_mem ⟨x,h⟩
  let u : T := ⟨π M.t, hi ⟨_,M.integral,rfl⟩⟩
  obtain ⟨e,he,he'⟩ := he
  obtain ⟨d,hd,hd'⟩ := hd
  refine hM.newton π hπ hS hk hp ha hb hc hl hw T
    (u := u) (e := u * ⟨e,hi he⟩) (d := u * ⟨d,hi hd⟩) (f := ⟨_,hi hf⟩)
    rfl he'.symm hd'.symm rfl ?_ ?_
  · exact Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
  · exact Ideal.le_radical (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

end KorasRussell.Stable
