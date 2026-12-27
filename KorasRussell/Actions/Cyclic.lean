module

public import KorasRussell.Actions.Free

/-!
# The fixed scheme of a cyclic group of order 2q

A primitive element in the first factor fixes x and y, and its fixed
scheme is cut out by z and t. The two components are separated by
the idempotent 1 + x^(d-1)y. Both occur over the complex numbers.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus MvPolynomial

variable {q d n m r : ℕ} {R S : Type} [CommRing R] [CommRing S]

theorem primitive (hr : 0 < r) : ∃ a : ℂˣ, IsPrimitiveRoot a r := by
  have hp := Complex.isPrimitiveRoot_exp r hr.ne'
  exact ⟨Units.mk0 _ (hp.ne_zero hr.ne'), IsPrimitiveRoot.coe_units_iff.mp hp⟩

theorem primitive_first {a : ℂˣ} (ha : IsPrimitiveRoot a r) :
    IsPrimitiveRoot ((a,1) : GroupT m ℂ) r := by
  refine ⟨Prod.ext ha.pow_eq_one (one_pow r),?_⟩
  intro k hk
  exact ha.dvd_of_pow_eq_one k (congrArg Prod.fst hk)

def separator (p : Model q d m R) := 1+p.1.x^(d-1)*p.1.y

theorem separator_sq (hq : 0 < q) (hd : 2 ≤ d) (p : Model q d m R)
    (hz : p.1.z = 0) (ht : p.1.t = 0) : separator p ^ 2 = separator p := by
  have he := p.1.eqn
  rw [hz,ht,zero_pow (by decide : 2 ≠ 0),zero_pow hq.ne',add_zero,add_zero] at he
  have he' : p.1.x * separator p = 0 := by
    rw [separator,mul_add,mul_one,← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]
    exact he
  rw [sq]
  apply sub_eq_zero.mp
  rw [← sub_one_mul,show separator p - 1 = p.1.x^(d-2)*p.1.y * p.1.x by
    rw [separator, add_sub_cancel_left,show d-1=d-2+1 by omega,pow_succ,mul_right_comm]]
  rw [mul_assoc]
  exact mul_eq_zero_of_right _ he'

variable [Algebra ℂ R] [Algebra ℂ S]

def constant (R : Type) [CommRing R] [Algebra ℂ R] (g : GroupT m ℂ) : GroupT m R :=
  groupMap (Algebra.ofId ℂ R) g

@[simp] theorem constant_self (g : GroupT m ℂ) : constant ℂ g = g := by
  exact Prod.ext (Units.ext rfl) (funext fun _ => Units.ext rfl)

theorem map_constant (f : R →ₐ[ℂ] S) (g : GroupT m ℂ) :
    groupMap f (constant R g) = constant S g :=
  Prod.ext (Units.ext (f.commutes _)) (funext fun _ => Units.ext (f.commutes _))

theorem fixed_coordinate {a : ℂˣ} {w : ℕ} (ha : IsPrimitiveRoot a r)
    (hw : 0 < w) (hwr : w < r) (v : R)
    (h : χ (Units.map (Algebra.ofId ℂ R).toRingHom.toMonoidHom a) w * v = v) :
    v = 0 := by
  have hn : χ a w ≠ 1 := by
    rw [χ,zpow_natCast]
    exact fun e => ha.pow_ne_one_of_pos_of_lt hw.ne' hwr (Units.ext e)
  have hu := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hn)).map (Algebra.ofId ℂ R)
  rw [map_sub,map_one,χ.map] at hu
  exact hu.mul_right_eq_zero.mp (by rw [sub_mul,one_mul,h,sub_self])

theorem cyclic_fixed {a : ℂˣ} (ha : IsPrimitiveRoot a (2*q)) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (p : Model q d m R) :
    act (constant R (a,1)) p = p ↔ p.1.z = 0 ∧ p.1.t = 0 := by
  constructor
  · intro h
    exact ⟨fixed_coordinate (w := q) ha (by omega) (by omega) _ (congrArg (fun r => r.1.z) h),
      fixed_coordinate (w := 2) ha (by decide) (by omega) _ (by
        rw [Nat.cast_ofNat]; exact congrArg (fun r => r.1.t) h)⟩
  · rintro ⟨hz,ht⟩
    have hx : χ a (2*q) = 1 := by
      rw [χ,show 2*(q:ℤ)=((2*q:ℕ):ℤ) by omega,zpow_natCast,ha.pow_eq_one,Units.val_one]
    have hy : χ a (wy q d) = 1 := by
      rw [χ,wy_period q d hd,zpow_neg,zpow_natCast,pow_mul,ha.pow_eq_one,one_pow,
        inv_one,Units.val_one]
    apply Prod.ext
    · apply Point.ext <;>
        simp only [act,Point.scale,constant,groupMap,← χ.map,hx,hy,hz,ht,map_one,one_mul,mul_zero]
    · funext i; simp [act,constant,groupMap]

theorem disconnected (e : Chart q d n m) (hq : 2 ≤ q) (hd : 2 ≤ d) :
    (action e).DisconnectedCyclic (2*q) := by
  obtain ⟨a,ha⟩ := primitive (show 0 < 2*q by omega)
  have h (R S : Type) [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
      (f : R →ₐ[ℂ] S) (p : Space n R) :
      f (separator (chart e p)) = separator (chart e (f ∘ p)) := by
    rw [← map_chart,separator,separator,map_add,map_one,map_mul,map_pow]
    rfl
  obtain ⟨F,hF⟩ := scalar_polynomial (n := n)
    (fun {_} _ _ p => separator (chart e p)) (fun {_ _} _ _ _ _ => h _ _)
  let p : Model q d m ℂ := (⟨1,-1,0,0, by simp [zero_pow (by omega : q ≠ 0)]⟩,0)
  refine ⟨(a,1), F, primitive_first ha, ?_, ⟨(chart e).symm p, ?_, ?_⟩,
    (chart e).symm (origin q d m (by omega) ℂ), ?_, ?_⟩
  · intro R _ _ v hv
    have hh := (cyclic_fixed ha hq hd (chart e v)).mp (by rw [← chart_act]; exact congrArg _ hv)
    rw [hF]
    exact separator_sq (by omega) hd _ hh.1 hh.2
  · have hh := (cyclic_fixed ha hq hd p).mpr ⟨rfl,rfl⟩
    rw [constant_self] at hh
    rw [act_unchart, hh]
  · rw [hF,Equiv.apply_symm_apply]
    simp [p,separator]
  · rw [act_unchart,origin_fixed]
  · rw [hF,Equiv.apply_symm_apply]
    simp [origin,separator]

end KorasRussell.Actions
