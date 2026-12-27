module

public import ComplexityTwo.Universal

/-!
The source chart, §§8–9, normalized by b = ρU. The normalized V and A
are V/ρ and a/ρ, respectively. J denotes the fixed Dⱼ(b') and H is
the parameter before adding the independent translation h'−h.
All existence statements work even for a zero divisor b. Uniqueness only
uses cancellation by b, as in the two universal coordinate rings.
-/
@[expose] public section

namespace ComplexityTwo.Source
open Finset
variable {R : Type*} [CommRing R] {n q i j : ℕ}

structure Data (R : Type*) [CommRing R] (n q i j : ℕ) where
  r : R
  δ : R
  κ : R
  τ : R
  k : R
  tInv : R
  bezout : q*i = (n+1)*j + 1
  kapp : κ = r^q * δ^j
  tau : τ = r^(n+1) * δ^i
  kinv : κ*k = 1
  tinv : τ*tInv = 1

@[ext] structure Input (R : Type*) where
  z : R
  t : R
  V : R
  a : R

@[ext] structure Output (R : Type*) where
  c : R
  C : R
  D : R
  h : R

variable (d : Data R n q i j) (b J : R)

def SourceEq (X : Input R) := X.z^(n+1) * X.t^q - d.δ = b*X.V
def TargetEq (Y : Output R) := Y.c*Y.D - b*Y.C = 1

def Chart (X : Input R) (Y : Output R) :=
  SourceEq d b X ∧ TargetEq b Y ∧
  Y.c = d.r*(X.z^i*X.t^j) + b*X.a ∧
  X.t = d.τ*Y.D^(n+1) + b*Y.h ∧
  ∃ s, X.z = Y.c^q*d.k + b*(s-J) ∧ Y.D = Y.c^n * X.t * d.tInv + s*b

theorem scalar_relations :
    d.κ^i = d.r*d.τ^j ∧ d.τ^q = d.δ*d.κ^(n+1) := by
  rw [d.kapp, d.tau]
  constructor
  · rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      d.bezout, pow_succ, Nat.mul_comm j i]
    ring
  · rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm i q, d.bezout, Nat.mul_comm j (n+1), Nat.mul_comm q (n+1), pow_succ]
    ring

theorem residue {a c : R} (h : Ideal.Quotient.mk (Ideal.span {b}) a =
    Ideal.Quotient.mk (Ideal.span {b}) c) : b ∣ a - c :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)

/-- All divisions by b in §8, expressed as divisibility in the ring. -/
theorem direct_divisions (X : Input R) (hX : SourceEq d b X)
    {c : R} (hc : c = d.r*(X.z^i*X.t^j) + b*X.a) :
    let e := c^n*X.t*d.tInv
    (b ∣ X.z - c^q*d.k) ∧ (b ∣ c*e - 1) ∧
      ∀ D, b ∣ D-e → b ∣ X.t - d.τ * D^(n+1) := by
  intro e
  let π := Ideal.Quotient.mk (Ideal.span {b})
  have hb : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hz : π X.z ^(n+1) * π X.t ^ q = π d.δ := by
    have hh := congrArg π (show X.z^(n+1)*X.t^q - d.δ = b*X.V from hX)
    rwa [map_sub, map_mul, map_pow, map_pow, map_mul, hb, zero_mul, sub_eq_zero] at hh
  have hc' : π c = π d.r * (π X.z^i*π X.t^j) := by
    rw [hc, map_add, map_mul, map_mul, map_pow, map_pow, map_mul, hb, zero_mul, add_zero]
  obtain ⟨hu,hv⟩ := Rows.monomial_id d.bezout (π X.z) (π X.t)
  rw [hz] at hu hv
  have ha : π c^q = π d.κ * π X.z := by
    rw [hc', mul_pow, hu, d.kapp, map_mul, map_pow, map_pow]
    ring
  have ht : π X.t * π c^(n+1) = π d.τ := by
    rw [hc', mul_pow, mul_left_comm, hv, d.tau, map_mul, map_pow, map_pow]
  have hk : π d.κ * π d.k = 1 := by rw [← map_mul, d.kinv, map_one]
  have hi : π d.τ * π d.tInv = 1 := by rw [← map_mul, d.tinv, map_one]
  have he : π c * π e = 1 := by
    dsimp only [e]
    rw [map_mul, map_mul, map_pow, ← hi, ← ht, pow_succ]
    ring
  refine ⟨residue b ?_, residue b ?_, fun D hD => residue b ?_⟩
  · change π X.z = π (c^q*d.k)
    rw [map_mul, map_pow, ha, mul_right_comm, hk, one_mul]
  · change π (c*e) = π 1
    rw [map_mul, he, map_one]
  · have hh : π D = π e := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hD)
    change π X.t = π (d.τ * D^(n+1))
    rw [map_mul, map_pow, hh, ← ht, mul_assoc, ← mul_pow, he, one_pow, mul_one]

theorem forward (X : Input R) (hX : SourceEq d b X) : ∃ Y, Chart d b J X Y := by
  let c := d.r*(X.z^i*X.t^j) + b*X.a
  let e := c^n*X.t*d.tInv
  obtain ⟨⟨a,ha⟩,⟨C,hC⟩,hD⟩ := direct_divisions d b X hX (c:=c) rfl
  let s := a + J
  let D := e+s*b
  obtain ⟨h,hh⟩ := hD D ⟨s,by dsimp only [D,e]; ring⟩
  refine ⟨⟨c,C+s*c,D,h⟩, hX, ?_, rfl, ?_, s, ?_, rfl⟩
  · change c*D - b*(C+s*c) = 1
    dsimp only [D,e]
    linear_combination hC
  · change X.t = d.τ*D^(n+1) + b*h
    linear_combination hh
  · change X.z = c^q*d.k + b*(a+J-J)
    linear_combination ha

/-- The two remaining divisions in the inverse, also used in §13. -/
theorem inverse_divisions (Y : Output R) (hY : TargetEq b Y) {z t : R}
    (hz : b ∣ z - Y.c^q*d.k) (ht : b ∣ t - d.τ*Y.D^(n+1)) :
    (b ∣ Y.c - d.r*(z^i*t^j)) ∧ (b ∣ z^(n+1)*t^q - d.δ) := by
  let π := Ideal.Quotient.mk (Ideal.span {b})
  have hb : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_refl _))
  have hz' : π z = π (Y.c^q*d.k) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr hz)
  have ht' : π t = π (d.τ*Y.D^(n+1)) := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ht)
  rw [map_mul,map_pow] at hz' ht'
  have hc : π Y.c * π Y.D = 1 := by
    have hh := congrArg π (show Y.c*Y.D-b*Y.C=1 from hY)
    rwa [map_sub, map_mul, map_mul, hb, zero_mul, sub_zero, map_one] at hh
  have hk : π d.κ * π d.k = 1 := by rw [← map_mul, d.kinv, map_one]
  obtain ⟨h₁,h₂⟩ := scalar_relations d
  have he₁ := congrArg π h₁
  have he₂ := congrArg π h₂
  rw [map_pow, map_mul, map_pow] at he₁ he₂
  constructor
  · apply residue b
    change π Y.c = π (d.r*(z^i*t^j))
    rw [map_mul,map_mul,map_pow,map_pow,hz',ht',mul_pow,mul_pow,← pow_mul,
      ← pow_mul (π Y.D), d.bezout, pow_succ]
    calc
      _ = π Y.c * ((π Y.c*π Y.D)^((n+1)*j) * (π d.κ*π d.k)^i) := by
        rw [hc,hk,one_pow,one_pow,one_mul,mul_one]
      _ = _ := by rw [mul_pow, mul_pow, he₁]; ring
  · apply residue b
    change π (z^(n+1)*t^q) = π d.δ
    rw [map_mul,map_pow,map_pow,hz',ht',mul_pow,mul_pow,← pow_mul,
      ← pow_mul (π Y.D), Nat.mul_comm q (n+1)]
    calc
      _ = π d.δ * ((π Y.c*π Y.D)^((n+1)*q) * (π d.κ*π d.k)^(n+1)) := by
        rw [mul_pow, mul_pow, he₂]
        ring
      _ = _ := by rw [hc,hk,one_pow,one_pow,one_mul,mul_one]

/-- Polynomial formula for s, with no division by b. -/
theorem decode_s (Y : Output R) (hY : TargetEq b Y) :
    let t := d.τ*Y.D^(n+1) + b*Y.h
    let s := -Y.D*Y.C*(∑ k ∈ range n, (Y.c*Y.D)^k) - Y.c^n*Y.h*d.tInv
    Y.D = Y.c^n*t*d.tInv + s*b := by
  intro t s
  have hc : Y.c * Y.D - 1 = b*Y.C := by
    change Y.c*Y.D-b*Y.C=1 at hY
    linear_combination hY
  have hg := mul_geom_sum (Y.c * Y.D) n
  rw [hc, mul_pow] at hg
  dsimp only [s,t]
  rw [pow_succ]
  linear_combination Y.D * hg - Y.c^n*Y.D^n*Y.D*d.tinv

theorem backward (Y : Output R) (hY : TargetEq b Y) : ∃ X, Chart d b J X Y := by
  let t := d.τ*Y.D^(n+1) + b*Y.h
  let s := -Y.D*Y.C*(∑ k ∈ range n, (Y.c*Y.D)^k) - Y.c^n*Y.h*d.tInv
  let z := Y.c^q*d.k + b*(s-J)
  have hz : b ∣ z - Y.c^q*d.k := ⟨s-J,by dsimp only [z]; ring⟩
  have ht : b ∣ t - d.τ*Y.D^(n+1) := ⟨Y.h,by dsimp only [t]; ring⟩
  obtain ⟨⟨a,ha⟩,⟨V,hV⟩⟩ := inverse_divisions d b Y hY hz ht
  exact ⟨⟨z,t,V,a⟩, hV, hY, (sub_eq_iff_eq_add'.mp ha), rfl, s, rfl, decode_s d b Y hY⟩

theorem forward_unique (hb : IsLeftRegular b) (X : Input R) (hX : SourceEq d b X) :
    ∃! Y, Chart d b J X Y := by
  obtain ⟨Y,hY⟩ := forward d b J X hX
  refine ⟨Y,hY,fun W hW => ?_⟩
  obtain ⟨_,h₁,h₂,h₃,s,h₄,h₅⟩ := hY
  obtain ⟨_,g₁,g₂,g₃,u,g₄,g₅⟩ := hW
  have hc := g₂.trans h₂.symm
  rw [hc] at g₄ g₅
  have hs : u = s := sub_left_inj.mp (hb (add_left_cancel (g₄.symm.trans h₄)))
  rw [hs] at g₅
  have hD := g₅.trans h₅.symm
  rw [hD] at g₃
  change W.c*W.D-b*W.C = 1 at g₁
  change Y.c*Y.D-b*Y.C = 1 at h₁
  rw [hc,hD] at g₁
  exact Output.ext hc (hb (sub_right_inj.mp (g₁.trans h₁.symm))) hD
    (hb (add_left_cancel (g₃.symm.trans h₃)))

theorem backward_unique (hb : IsLeftRegular b) (Y : Output R) (hY : TargetEq b Y) :
    ∃! X, Chart d b J X Y := by
  obtain ⟨X,hX⟩ := backward d b J Y hY
  refine ⟨X,hX,fun W hW => ?_⟩
  obtain ⟨h₁,_,h₂,h₃,s,h₄,h₅⟩ := hX
  obtain ⟨g₁,_,g₂,g₃,u,g₄,g₅⟩ := hW
  have ht := g₃.trans h₃.symm
  rw [ht] at g₅
  have hs' := add_left_cancel (g₅.symm.trans h₅)
  rw [mul_comm u, mul_comm s] at hs'
  have hs : u = s := hb hs'
  rw [hs] at g₄
  have hz := g₄.trans h₄.symm
  rw [hz,ht] at g₂
  change W.z^(n+1)*W.t^q-d.δ=b*W.V at g₁
  rw [hz,ht] at g₁
  exact Input.ext hz ht (hb (g₁.symm.trans h₁)) (hb (add_left_cancel (g₂.symm.trans h₂)))

end ComplexityTwo.Source
