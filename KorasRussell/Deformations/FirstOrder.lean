module

public import KorasRussell.Deformations.Scaling
public import KorasRussell.CyclicCovers.Maps
public import Mathlib.NumberTheory.Multiplicity

/-!
# Reduction to the Jacobian algebra

The first-order coefficient of an isomorphism over the axis is
independent of the choice of lifts of the two cusp coordinates
after projection to the Jacobian algebra.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S]

theorem power_expansion (x a b : R) (n : ℕ) :
    ∃ r : R, (a+x*b)^n = a^n + x*(n*a^(n-1)*b + x*r) := by
  obtain ⟨r,hr⟩ := sq_dvd_add_pow_sub_sub (x*b) a n
  exact ⟨b^2*r,by linear_combination hr⟩

theorem power_change (π : R →+* S) {x : R} (hx : π x = 0)
    {a b : R} (h : x ∣ b-a) (n : ℕ) (hn : π a ^ (n-1) = 0) :
    ∃ r : R, b^n = a^n + x*r ∧ π r = 0 ∧ π b = π a := by
  obtain ⟨u,hu⟩ := h
  have he : b = a+x*u := by linear_combination hu
  obtain ⟨r,hr⟩ := power_expansion x a u n
  refine ⟨n*a^(n-1)*u + x*r,by rw [he,hr],?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_pow,hn,map_mul,hx]
    ring
  · rw [he,map_add,map_mul,hx,zero_mul,add_zero]

variable [Algebra k R] [Algebra k S] {p q d e m : ℕ} {P Q : Trio k}

theorem first_order (hd : 2 ≤ d) (he : 2 ≤ e)
    (π : R →ₐ[k] S) {x y z t Y Z T c : R}
    (hx : π x = 0) (hz : π z ^ (p-1) = 0) (ht : π t ^ (q-1) = 0)
    (hx' : IsLeftRegular x)
    (hf : form p q d Q x y z t = 0) (hg : form p q e P x Y Z T = 0)
    (hZ : x ∣ Z - c ^ q * z) (hT : x ∣ T - c ^ p * t) :
    at3 P 0 (π c ^ q * π z) (π c ^ p * π t) =
      π c ^ (p*q) * at3 Q 0 (π z) (π t) := by
  obtain ⟨r,hr,hr',hZ'⟩ := power_change π.toRingHom hx hZ p (by
    change π (c^q*z)^(p-1) = _
    rw [map_mul,mul_pow,hz,mul_zero])
  obtain ⟨s,hs,hs',hT'⟩ := power_change π.toRingHom hx hT q (by
    change π (c^p*t)^(q-1) = _
    rw [map_mul,mul_pow,ht,mul_zero])
  rw [mul_pow,← pow_mul,Nat.mul_comm q p] at hr
  rw [mul_pow,← pow_mul] at hs
  rw [form,show d=d-1+1 by omega,pow_succ x] at hf
  rw [form,show e=e-1+1 by omega,pow_succ x] at hg
  have h : r+s+at3 P x Z T + x^(e-1)*Y =
      c^(p*q)*(at3 Q x z t+x^(d-1)*y) := by
    apply hx'
    linear_combination hg - c^(p*q)*hf - hr - hs
  have H := congrArg π h
  change π Z = π (c^q*z) at hZ'
  change π T = π (c^p*t) at hT'
  change π r = 0 at hr'
  change π s = 0 at hs'
  simpa only [map_add,map_mul,map_pow,map_at3,hZ',hT',hx,hr',hs',zero_add,add_zero,
    zero_pow (by omega : d-1 ≠ 0),zero_pow (by omega : e-1 ≠ 0),zero_mul] using H

theorem mapped_relation (Q : Trio k) (p q d : ℕ) (f : Base p q d Q →ₐ[k] R) :
    form p q d Q (f (x p q d Q)) (f (y p q d Q)) (f (z p q d Q)) (f (t p q d Q)) = 0 := by
  rw [← map_form,relation,map_zero]

theorem regular_stabilized (Q : Trio k) (p q d m : ℕ) (hq : 0 < q) (hd : 0 < d) :
    IsLeftRegular (C (x p q d Q) : Stabilized p q d Q m) := by
  intro f g h
  change C (x p q d Q)*f = C (x p q d Q)*g at h
  ext i
  apply (regular p q d Q hq hd).left
  simpa only [coeff_C_mul] using
    congrArg (fun w : Stabilized p q d Q m => w.coeff i) h

abbrev Jac (k : Type*) [CommRing k] (p q : ℕ) := Plane k ⧸ jacobian k p q

def residue (k : Type*) [CommRing k] (p q : ℕ) : Plane k →ₐ[k] Jac k p q :=
  Ideal.Quotient.mkₐ k _

theorem match_of_residue (P Q : Trio k) (p q : ℕ) (c : k)
    (h : let j := residue k p q
         let u := algebraMap k (Jac k p q) c
         at3 P 0 (u^q*j (X 0)) (u^p*j (X 1)) = u^(p*q)*at3 Q 0 (j (X 0)) (j (X 1))) :
    matchAt p q Q P c := by
  let j := residue k p q
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change j (_ - _) = 0
  simp only [map_sub,map_mul,map_pow,map_at3,map_zero,
    show j (C c) = algebraMap k (Jac k p q) c from j.commutes _,sub_eq_zero]
  exact h

theorem specialization (Q : Trio k) (d m : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ π : Stabilized p q d Q m →ₐ[k] Jac k p q,
      π (C (x p q d Q)) = 0 ∧ π (C (z p q d Q)) = residue k p q (X 0) ∧
      π (C (t p q d Q)) = residue k p q (X 1) ∧
      π (C (z p q d Q))^(p-1) = 0 ∧ π (C (t p q d Q))^(q-1) = 0 := by
  let J := Jac k p q
  let j := residue k p q
  have hz : j (X 0) ^ (p-1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have ht : j (X 1) ^ (q-1) = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hf : form p q d Q 0 0 (j (X 0)) (j (X 1)) = 0 := by
    have H {n : ℕ} (a : J) (hn : 0 < n) (ha : a^(n-1)=0) : a^n=0 := by
      rw [show n=n-1+1 by omega,pow_succ,ha,zero_mul]
    rw [form,zero_mul,mul_zero,H _ hp hz,H _ hq ht]
    ring
  let π := PolynomialCover.extend (lift _ _ _ _ _ _ _ _ hf) (fun _ : Fin m => (0 : J))
  refine ⟨π,?_,?_,?_,?_,?_⟩ <;> simp only [π,PolynomialCover.extend_C,lift_x,lift_z,lift_t]
  · rfl
  · rfl
  · exact hz
  · exact ht

theorem necessary [IsAlgClosed k]
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hc : Nat.Coprime p q) (hd : 2 ≤ d) (he : 2 ≤ e)
    (E : Stabilized p q e P m ≃ₐ[k] Stabilized p q d Q m)
    (hE : E (C (x p q e P)) = C (x p q d Q)) :
    ∃ c : k, c ≠ 0 ∧ matchAt p q Q P c := by
  obtain ⟨c,hc',hZ,hT⟩ := scaling hp hq hc (by omega) (by omega) E hE
  obtain ⟨π,hax,haz,hat,hz,ht⟩ := specialization Q d m
    (by omega : 0 < p) (by omega : 0 < q)
  let a := IsScalarTower.toAlgHom k (Base p q d Q) (Stabilized p q d Q m)
  let b := E.toAlgHom.comp (IsScalarTower.toAlgHom k (Base p q e P) (Stabilized p q e P m))
  have h₁ := mapped_relation (R := Stabilized p q d Q m) Q p q d a
  have h₂ := mapped_relation (R := Stabilized p q d Q m) P p q e b
  have hb : b (x p q e P) = C (x p q d Q) := hE
  rw [hb] at h₂
  have hreg := regular_stabilized Q p q d m (by omega) (by omega)
  have hh := first_order (R := Stabilized p q d Q m) (S := Jac k p q) (p := p) (q := q) (Q := Q) (P := P)
    (x := C (x p q d Q)) (z := C (z p q d Q)) (t := C (t p q d Q))
    (y := C (y p q d Q)) (Y := b (y p q e P)) (Z := b (z p q e P)) (T := b (t p q e P))
    (c := algebraMap k (Stabilized p q d Q m) c) hd he π hax hz ht hreg h₁ h₂ hZ hT
  rw [haz,hat,π.commutes] at hh
  exact ⟨c,hc',match_of_residue P Q p q c hh⟩

end KorasRussell.Deformations
