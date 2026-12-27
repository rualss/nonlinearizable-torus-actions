module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
Receiving chart in §§9–10 and the pole-cancellation identity of §14.
The symbols p and q in the equivalence below denote the exponents minus 1.
-/
@[expose] public section

namespace ComplexityTwo.Target
open Finset
variable {R : Type*} [CommRing R]

/-- Polynomial coefficients of the Bézout identity. -/
def splitW (p q : ℕ) (Z T C D : R) :=
  let m := p+q-1
  ∑ k ∈ range (m+1), if q ≤ k then
    T^(k-q)*(-C)^k*(Z*D)^(m-k)*(m.choose k : R) else 0

def splitY (p q : ℕ) (Z T C D : R) :=
  let m := p+q-1
  ∑ k ∈ range (m+1), if q ≤ k then 0 else
    (-C*T)^k*Z^(m-k-p)*D^(m-k)*(m.choose k : R)

theorem split_identity (p q : ℕ) (Z T C D : R) :
    splitW p q Z T C D * T^q + splitY p q Z T C D * Z^p = (Z*D-T*C)^(p+q-1) := by
  let m := p+q-1
  rw [show Z*D-T*C = -C*T+Z*D by ring, add_pow, splitW, splitY]
  dsimp only
  rw [sum_mul, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  by_cases h : q ≤ k
  · rw [ite_eq_left h, ite_eq_left h, zero_mul, add_zero, mul_pow]
    have he : T^(k-q) * T^q = T^k := by rw [← pow_add, Nat.sub_add_cancel h]
    linear_combination (-C)^k*(Z*D)^(m-k)*(m.choose k : R)*he
  · rw [ite_eq_right h, ite_eq_right h, zero_mul, zero_add, mul_pow Z D]
    have he : Z^(m-k-p) * Z^p = Z^(m-k) := by
      rw [← pow_add, Nat.sub_add_cancel (by dsimp only [m]; omega)]
    linear_combination (-C*T)^k*D^(m-k)*(m.choose k : R)*he

theorem bezout (p q : ℕ) {Z T C D : R} (h : Z*D-T*C=1) :
    splitW p q Z T C D * T^q + splitY p q Z T C D * Z^p = 1 := by
  rw [split_identity, h, one_pow]

/-- The coefficient of the difference of two particular solutions is unique. -/
theorem difference {u v A B S T : R} (h : A*T+B*S=1) (h' : u*T+v*S=0) :
    ∃! γ, u=γ*S ∧ v= -γ*T := by
  refine ⟨B*u-A*v, ⟨?_, ?_⟩, ?_⟩
  · linear_combination -u*h + A*h'
  · linear_combination -v*h + B*h'
  · rintro γ ⟨hu,hv⟩
    linear_combination -γ*h - B*hu + A*hv

/-- Two-sided parametrization of solutions of W*T + Y*S = -x. -/
theorem solution {x ξ W₀ Y₀ S T W Y : R} (hx : x*ξ=1)
    (h₀ : W₀*T+Y₀*S = -x) (h : W*T+Y*S = -x) :
    let σ := (Y*W₀-W*Y₀)*ξ^2
    W = W₀+x*σ*S ∧ Y = Y₀-x*σ*T := by
  intro σ
  have he : x*σ = (Y*W₀-W*Y₀)*ξ := by
    dsimp only [σ]
    linear_combination (Y*W₀-W*Y₀)*ξ*hx
  rw [he]
  constructor
  · linear_combination W*ξ*h₀ - W₀*ξ*h - (W-W₀)*hx
  · linear_combination Y*ξ*h₀ - Y₀*ξ*h - (Y-Y₀)*hx

theorem read_sigma {x ξ W₀ Y₀ S T : R} (hx : x*ξ=1) (h₀ : W₀*T+Y₀*S = -x) (σ : R) :
    ((Y₀-x*σ*T)*W₀-(W₀+x*σ*S)*Y₀)*ξ^2 = σ := by
  linear_combination -x*σ*ξ^2*h₀ + σ*(x*ξ+1)*hx

theorem lower_row {Z T C D C₀ D₀ : R} (h : Z*D-T*C=1) (h₀ : Z*D₀-T*C₀=1) :
    let η := C*D₀-D*C₀
    C = C₀+η*Z ∧ D = D₀+η*T := by
  intro η
  dsimp only [η]
  constructor
  · linear_combination C₀*h-C*h₀
  · linear_combination D₀*h-D*h₀

theorem read_eta {Z T C₀ D₀ : R} (h₀ : Z*D₀-T*C₀=1) (η : R) :
    (C₀+η*Z)*D₀-(D₀+η*T)*C₀ = η := by
  linear_combination η*h₀

/-- Formula for reading y from the distinguished completion, including p=2. -/
theorem recover_y {Z T x ξ w y : R} (p q : ℕ) (hx : x*ξ=1)
    (h : w*T^(q+1)+y*Z^(p+2) = -x) :
    let C := w*T^q*ξ+y*Z
    let D := -y*Z^(p+1)*ξ+y*T
    let u := C-w*T^q*ξ
    let v := D+u*Z^p*ξ
    Z*D-T*C=1 ∧ u*D-v*C = y := by
  intro C D u v
  have he : Z*D-T*C=1 := by
    dsimp only [C,D]
    rw [pow_succ, pow_succ _ (p+1)] at h
    linear_combination -ξ*h + hx
  have hu : u=y*Z := by dsimp only [u,C]; ring
  have hv : v=y*T := by dsimp only [v,D]; rw [hu,pow_succ]; ring
  rw [hu,hv]
  exact ⟨he,by linear_combination y*he⟩

/-- Both regularity identities from §14 without any divisibility assumption on σ. -/
theorem cancellation {x ξ W₀ Y₀ S T : R} (hx : x*ξ=1) (h₀ : W₀*T+Y₀*S = -x)
    (w y h : R) :
    let σ := h + (y*W₀-w*Y₀)*ξ^2-y
    let E := x+w*T+y*S
    W₀ + x*σ*S = w + W₀*ξ*E + x*(h-y)*S ∧
    Y₀ - x*σ*T = y + Y₀*ξ*E - x*(h-y)*T := by
  dsimp only
  constructor
  · linear_combination -w*ξ*h₀ + ((y*W₀-w*Y₀)*ξ*S+w-W₀)*hx
  · linear_combination -y*ξ*h₀ + (-(y*W₀-w*Y₀)*ξ*T+y-Y₀)*hx

variable (p q : ℕ) (x ξ Z T : R) (ψ : R → R → R)

abbrev In := {a : R × R × R // Z*a.2.1-T*a.1=1}
abbrev Out := {a : R × R × R // a.1*T^(q+1)+a.2.1*Z^(p+1) = -x}

def W₀ (C D : R) := -x*splitW (p+1) (q+1) Z T C D
def Y₀ (C D : R) := -x*splitY (p+1) (q+1) Z T C D

theorem eq₀ (C D : R) (h : Z*D-T*C=1) :
    W₀ p q x Z T C D*T^(q+1)+Y₀ p q x Z T C D*Z^(p+1)= -x := by
  rw [W₀, Y₀, mul_assoc, mul_assoc, ← mul_add, bezout _ _ h, mul_one]

theorem det₀ (hx : x*ξ=1) (W Y : R) (h : W*T^(q+1)+Y*Z^(p+1) = -x) :
    Z*(-Y*Z^p*ξ)-T*(W*T^q*ξ)=1 := by
  rw [pow_succ,pow_succ] at h
  linear_combination -ξ*h + hx

/-- Coordinates C,D,h to W,Y,η, allowing any polynomial shift ψ in the
lower row with external parameters fixed. -/
def forward (a : In Z T) : Out p q x Z T :=
  let C := a.val.1
  let D := a.val.2.1
  let σ := a.val.2.2+ψ C D
  let W := W₀ p q x Z T C D+x*σ*Z^(p+1)
  let Y := Y₀ p q x Z T C D-x*σ*T^(q+1)
  let η := C*(-Y*Z^p*ξ)-D*(W*T^q*ξ)
  ⟨(W,Y,η), by
    change W*T^(q+1)+Y*Z^(p+1)= -x
    dsimp only [W,Y]
    linear_combination eq₀ p q x Z T C D a.property⟩

def backward (hx : x*ξ=1) (a : Out p q x Z T) : In Z T :=
  let W := a.val.1
  let Y := a.val.2.1
  let η := a.val.2.2
  let C := W*T^q*ξ+η*Z
  let D := -Y*Z^p*ξ+η*T
  let σ := (Y*W₀ p q x Z T C D - W*Y₀ p q x Z T C D)*ξ^2
  ⟨(C,D,σ-ψ C D), by
    change Z*D-T*C=1
    dsimp only [C,D]
    linear_combination det₀ p q x ξ Z T hx W Y a.property⟩

theorem back_forward (hx : x*ξ=1) (a : In Z T) :
    backward p q x ξ Z T ψ hx (forward p q x ξ Z T ψ a) = a := by
  obtain ⟨⟨C,D,h⟩,ha⟩ := a
  change Z*D-T*C=1 at ha
  let A := W₀ p q x Z T C D
  let B := Y₀ p q x Z T C D
  let σ := h+ψ C D
  let W := A+x*σ*Z^(p+1)
  let Y := B-x*σ*T^(q+1)
  let η := C*(-Y*Z^p*ξ)-D*(W*T^q*ξ)
  have he : A*T^(q+1)+B*Z^(p+1) = -x := eq₀ _ _ _ _ _ _ _ ha
  have hw : W*T^(q+1)+Y*Z^(p+1) = -x := by dsimp only [W,Y]; linear_combination he
  obtain ⟨hc,hd⟩ := lower_row ha (det₀ _ _ _ _ _ _ hx _ _ hw)
  have hs : (Y*A-W*B)*ξ^2 = σ := read_sigma hx he σ
  apply Subtype.ext
  change (W*T^q*ξ+η*Z, -Y*Z^p*ξ+η*T,
    (Y*W₀ p q x Z T (W*T^q*ξ+η*Z) (-Y*Z^p*ξ+η*T) -
     W*Y₀ p q x Z T (W*T^q*ξ+η*Z) (-Y*Z^p*ξ+η*T))*ξ^2 -
     ψ (W*T^q*ξ+η*Z) (-Y*Z^p*ξ+η*T)) = (C,D,h)
  change C = W*T^q*ξ+η*Z at hc
  change D = -Y*Z^p*ξ+η*T at hd
  rw [← hc, ← hd]
  change (C,D,(Y*A-W*B)*ξ^2-ψ C D) = (C,D,h)
  rw [hs,show σ-ψ C D=h by dsimp only [σ]; ring]

theorem forward_back (hx : x*ξ=1) (a : Out p q x Z T) :
    forward p q x ξ Z T ψ (backward p q x ξ Z T ψ hx a) = a := by
  obtain ⟨⟨W,Y,η⟩,ha⟩ := a
  change W*T^(q+1)+Y*Z^(p+1) = -x at ha
  let C := W*T^q*ξ+η*Z
  let D := -Y*Z^p*ξ+η*T
  let A := W₀ p q x Z T C D
  let B := Y₀ p q x Z T C D
  let σ := (Y*A-W*B)*ξ^2
  have hd := det₀ p q x ξ Z T hx W Y ha
  have he : Z*D-T*C=1 := by dsimp only [C,D]; linear_combination hd
  have h₀ : A*T^(q+1)+B*Z^(p+1) = -x := eq₀ _ _ _ _ _ _ _ he
  obtain ⟨hw,hy⟩ := solution hx h₀ ha
  have hη : C*(-Y*Z^p*ξ)-D*(W*T^q*ξ) = η := read_eta hd η
  change W=A+x*σ*Z^(p+1) at hw
  change Y=B-x*σ*T^(q+1) at hy
  apply Subtype.ext
  let s := σ-ψ C D + ψ C D
  change (A+x*s*Z^(p+1),B-x*s*T^(q+1),
    C*(-(B-x*s*T^(q+1))*Z^p*ξ)-D*((A+x*s*Z^(p+1))*T^q*ξ)) = (W,Y,η)
  rw [show s=σ by dsimp only [s]; ring, ← hw, ← hy, hη]

def coordinateEquiv (hx : x*ξ=1) : In Z T ≃ Out p q x Z T where
  toFun := forward p q x ξ Z T ψ
  invFun := backward p q x ξ Z T ψ hx
  left_inv := back_forward p q x ξ Z T ψ hx
  right_inv := forward_back p q x ξ Z T ψ hx

end ComplexityTwo.Target
