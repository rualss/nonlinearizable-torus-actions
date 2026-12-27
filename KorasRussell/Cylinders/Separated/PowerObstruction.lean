module

public import KorasRussell.Cylinders.Separated.RotationAction

/-!
# Exclusion of powers centred on the plane

At a fixed section the rotation forces one of the cusp coordinates
to be divisible by the value of x. The equation and unique factorization
then imply that this value is a power. The contact obstruction rules it out.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

universe u

variable {k T : Type u} [Field k] [IsAlgClosed k] [CommRing T] [IsDomain T] [Algebra k T]
variable {p q d n : ℕ}

omit [IsDomain T] in
theorem extract_power [UniqueFactorizationMonoid T]
    (hs : ∀ a : T, IsUnit a ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k T c = a)
    {b y z t : T} (hp : 2 ≤ p) (hq : 2 ≤ q) (hd : 2 ≤ d) (hz : b ∣ z)
    (he : b + b^d*y + z^p + t^q = 0) : ∃ H, b = H^q := by
  let : GCDMonoid T := UniqueFactorizationMonoid.toGCDMonoid T
  have hb : b^2 ∣ b^d*y + z^p := dvd_add
    (dvd_mul_of_dvd_left (pow_dvd_pow b hd) _) ((pow_dvd_pow_of_dvd hz 2).trans (pow_dvd_pow z hp))
  obtain ⟨r,hr⟩ := hb
  rw [add_assoc b, hr] at he
  have hc : IsCoprime b (-(1+b*r)) := ⟨-r,-1,by ring⟩
  have hg : IsUnit (gcd b (-(1+b*r))) := hc.isRelPrime (gcd_dvd_left _ _) (gcd_dvd_right _ _)
  have he' : b * (-(1+b*r)) = t^q := by
    rw [eq_neg_of_add_eq_zero_right he]
    ring
  obtain ⟨H,v,hv⟩ := exists_associated_pow_of_mul_eq_pow hg he'
  obtain ⟨c,_,hc'⟩ := (hs v).mp v.isUnit
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq c (show 0 < q by omega)
  exact ⟨H*algebraMap k T w, by rw [mul_pow, ← map_pow, hw, hc', hv]⟩

namespace Presentation

variable (M : Presentation k T p q d)
variable {a b : T} {c : k}

private theorem power_contact {m : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (h : X - C (algebraMap k T c) ∈ M.locus)
    (hx : M.x = form a b ((X-C (algebraMap k T c))^n))
    (hb : ∃ H, b = H^m) : False := by
  obtain ⟨H,rfl⟩ := hb
  let L : T[X] := X-C (algebraMap k T c)
  have hL : L ∈ M.locus := h
  have hH : C H ∈ M.locus := by
    have hu := M.locus.sub_mem M.x_mem
      (M.locus.mul_mem_left (C a) (M.locus.pow_mem_of_mem h n (show 0 < n by omega)))
    rw [hx, form, add_sub_cancel_left, map_pow] at hu
    exact M.locus_prime.mem_of_pow_mem _ hu
  have hQ : 2 ≤ (X^m : k[X]).natDegree := by rw [natDegree_X_pow]; exact hm
  have hd : aeval (C H) (derivative (X ^ m : k[X])) ∈ M.locus := by
    rw [derivative_X_pow, _root_.map_mul, _root_.map_pow, aeval_X]
    exact M.locus.mul_mem_left _ (M.locus.pow_mem_of_mem hH (m-1) (show 0 < m-1 by omega))
  have hg : C a * L^(n-1) ∈ M.locus :=
    M.locus.mul_mem_left _ (M.locus.pow_mem_of_mem hL (n-1) (show 0 < n-1 by omega))
  apply M.contact _ hQ _ _ _ hd hg hL
  rw [hx, form, map_pow, _root_.map_pow, aeval_X, add_comm, mul_assoc (C a),
    ← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]

theorem excluded_power [CharZero k] [UniqueFactorizationMonoid T] (hn : 2 ≤ n)
    (h : X - C (algebraMap k T c) ∈ M.locus)
    (hx : M.x = form a b ((X-C (algebraMap k T c))^n)) : False := by
  obtain ⟨ζ,hζ,hζ'⟩ := rotation_factor k hn
  have hne : ζ ≠ 0 := by
    intro he
    rw [he, zero_pow (show n ≠ 0 by omega)] at hζ
    exact zero_ne_one hζ
  have hs : rotate c ζ M.x = M.x := by rw [hx, rotate_power c hζ]
  let r := algebraMap k T c
  have he : M.x.eval r = b := by
    rw [hx, form, eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_C,
      show r = algebraMap k T c from rfl, sub_self, zero_pow (show n ≠ 0 by omega),
      mul_zero, zero_add, eval_C]
  have hu := congrArg (eval r) M.equation
  rw [eval_add, eval_add, eval_add, eval_mul, eval_pow, eval_pow, eval_pow, he, eval_zero] at hu
  obtain ⟨ε,hε⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) M.qpos
  have hd := M.rotation_divides h hne hζ' hs hε
  change M.x.eval r ∣ M.z.eval r ∨ M.x.eval r ∣ M.t.eval r at hd
  rw [he] at hd
  have hf := M.coefficients.2.2.2
  rcases hd with hz|ht
  · exact M.power_contact M.hq hn h hx (extract_power hf M.hp M.hq M.hd hz hu)
  · rw [add_right_comm _ (M.z.eval r ^ p)] at hu
    exact M.power_contact M.hp hn h hx (extract_power hf M.hq M.hp M.hd ht hu)

end Presentation
end KorasRussell.Cylinders.Separated
