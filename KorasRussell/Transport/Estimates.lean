module

public import KorasRussell.Transport.Residues
public import KorasRussell.Transport.InputDensity

/-!
# Lifting the output estimates

The Newton multiplier furnishes a second conclusion. The conductor
squared and the derivative of the quadratic equation generate an element
congruent to one. This will give a contracting iteration for nearby data.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Approx

variable {k R Q : Type*} [CommRing k] [CommRing R] [CommRing Q]
    [Algebra k R] [Algebra k Q]

def GoodPair (M : Parameter k R) (E H : R) : Prop :=
  ∃ α β : R, α*E^2 + β*H - 1 ∈ M.ball 1

theorem goodPair_of_error (M : Parameter k R) (π : R →ₐ[k] Q)
    (hπ : Function.Surjective π) {E H l : R}
    (hk : ∀ a, π a = 0 → E ∣ a)
    (T : Subalgebra (M.O.map π) Q) [Module.Finite (M.O.map π) T]
    {u d : T} (hu : (u:Q) = π M.t) (hd : (d:Q) = π (1-l*H))
    (h : d ∈ (Ideal.span {u}).radical) : GoodPair M E H := by
  obtain ⟨m,a,ha,he⟩ := M.high_pow π hπ T hu h 1
  rw [hd,pow_one,← map_pow, ← map_mul] at he
  obtain ⟨r, hr⟩ := hk _ (show π ((1-l*H)^m-M.t*a) = 0 by rw [map_sub, he, sub_self])
  have hdvd : H ∣ 1-(1-l*H)^m := by
    have h₀ : H ∣ 1-(1-l*H) := by rw [sub_sub_cancel]; exact dvd_mul_left _ _
    simpa only [one_pow] using h₀.trans (sub_dvd_pow_sub_pow 1 (1-l*H) m)
  obtain ⟨s,hs⟩ := hdvd
  have hh : E*r + H*s = 1-M.t*a := by linear_combination -hr - hs
  refine ⟨r^2, 2*E*r*s+H*s^2, M.t*a^2-2*a,
    M.O.sub_mem (M.O.mul_mem M.integral (M.O.pow_mem ha _))
      (M.O.mul_mem (M.O.natCast_mem 2) ha), ?_⟩
  rw [pow_one]
  linear_combination (E*r+H*s+1-M.t*a)*hh

theorem clear_positive (M : Parameter k R) {c : R} (hc : c ∈ M.ball 1) (G : R) :
    ∃ n : ℕ, 0 < n ∧ ∃ a ∈ M.O, G*c^n = M.t*a := by
  obtain ⟨r, hr, he⟩ := hc
  rw [pow_one] at he
  obtain ⟨l,hl⟩ := M.clear G
  refine ⟨l+1, Nat.succ_pos _, _, M.O.mul_mem hl (M.O.pow_mem hr (l+1)), ?_⟩
  rw [he, mul_pow, pow_succ M.t]
  ring

/-- A single calculation in a finite subalgebra gives both radical
bounds and the expressions for their images in the quotient. -/
theorem finite_estimates {T : Type*} [CommRing T] (f : T →+* Q) {n : ℕ} (hn : 0 < n)
    (t V A c X U J r L i : T) (G ci : Q) (hi : 2*i = 1) (ha : t ∣ A) (hc : t ∣ c)
    (hv : V*(V-1)^2 = -(c*r)*J)
    (hl : (L-A-r)^2 = 4*A*r) (hL : L*(V^2+r) = A*V)
    (hu : G*f U = -f c) (hx : X = U+c*V) (hj : X*J = (V-1)^2)
    (hg : ∃ a : T, G*f (c^n) = f (t*a)) (he : G*f (V^2+r) = f V)
    (hL' : f L = f A * G) (hci : f c * ci = 1) :
    let I := G*(1+f r)^(2*n)
    let l := G*correction (f A) I (f r) (f i) n*ci
    ∃ e d y : T, e ∈ (Ideal.span {t}).radical ∧ d ∈ (Ideal.span {t}).radical ∧
      f e = guess (f L) I - f V ∧ f d = 1-l*(2*f c*f V + f U) ∧ f y = f c*l := by
  obtain ⟨I,D,hI,hD,hI'⟩ := make_indicator f t c U X V J r G hc hu hx hj hg he
  obtain ⟨he',hd'⟩ := indicator_estimate hn t V A c J r L I D i hi ha hc hv hl hL hD hI'
  obtain ⟨hy,hlin⟩ := correction_eq (V := f V) (i := f i) hu hci hL' hI
  refine ⟨_,_,scaled L I i, he', hd', ?_, ?_, ?_⟩
  · rw [guess, map_sub, map_sub, hI, guess]
  · simp only [errorLinear, scaled, correction, map_sub, map_add, map_mul, map_one, map_ofNat,
      map_pow]
    simpa only [hI, errorLinear, correction, scaled] using hlin.symm
  · simp only [scaled, map_sub, map_mul, map_ofNat, map_one]
    simpa only [hI, correction, scaled] using hy.symm

end KorasRussell.Stable
