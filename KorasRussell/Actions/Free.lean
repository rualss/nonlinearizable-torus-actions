module

public import KorasRussell.Actions.Model
public import KorasRussell.Actions.Regular

/-! # The free locus, effectiveness and the unique fixed point -/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus MvPolynomial

variable {q d n m : ℕ} {R S : Type} [CommRing R] [CommRing S]

/-- At this point the open function is one over every test algebra. -/
def testPoint (q d m : ℕ) (R : Type) [CommRing R] : Model q d m R :=
  (⟨1,-3,1,1,by simp only [one_pow]; ring⟩,1)

def freeFunction (p : Model q d m R) := p.1.z*p.1.t * ∏ i, p.2 i

@[simp] theorem test_value (q d m : ℕ) (R : Type) [CommRing R] :
    freeFunction (testPoint q d m R) = 1 := by simp [freeFunction,testPoint]

theorem recover (hq : Odd q) {a b : Rˣ} (hz : χ a q = χ b q) (ht : χ a 2 = χ b 2) :
    a = b := by
  obtain ⟨l,rfl⟩ := hq
  have he : a^((2*l+1:ℕ):ℤ) = b^((2*l+1:ℕ):ℤ) := Units.ext hz
  have h : a^(2:ℤ) = b^(2:ℤ) := Units.ext ht
  rw [show ((2*l+1:ℕ):ℤ) = 2*(l:ℤ)+1 by omega, zpow_add,zpow_add,zpow_mul,zpow_mul,
    h,zpow_one,zpow_one] at he
  exact mul_left_cancel he

theorem free (hq : Odd q) (p : Model q d m R) (hu : IsUnit (freeFunction p)) :
    Function.Injective (fun g => act g p) := by
  rw [freeFunction,IsUnit.mul_iff,IsUnit.mul_iff,IsUnit.prod_iff] at hu
  intro g h eq
  apply Prod.ext
  · exact recover hq (hu.1.1.mul_right_cancel (congrArg (fun r => r.1.z) eq))
      (hu.1.2.mul_right_cancel (congrArg (fun r => r.1.t) eq))
  · funext i
    exact Units.ext ((hu.2 i (Finset.mem_univ _)).mul_right_cancel (congrArg (fun r => r.2 i) eq))

def origin (q d m : ℕ) (hq : 0 < q) (R : Type) [CommRing R] : Model q d m R :=
  (⟨0,0,0,0,by simp [zero_pow hq.ne']⟩,0)

theorem origin_fixed (hq : 0 < q) (g : GroupT m R) : act g (origin q d m hq R) = origin q d m hq R := by
  apply Prod.ext
  · apply Point.ext <;> simp [origin,act,Point.scale]
  · funext i; simp [origin,act]

theorem wy_period (q d : ℕ) (hd : 2 ≤ d) : wy q d = -((2*q*(d-1) : ℕ) : ℤ) := by
  unfold wy
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,Nat.cast_ofNat]

theorem wy_ne (q d : ℕ) (hq : 0 < q) (hd : 2 ≤ d) : wy q d ≠ 0 := by
  rw [wy_period _ _ hd,neg_ne_zero,Nat.cast_ne_zero]
  exact (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hq) (by omega : 0 < d-1)).ne'

theorem model_fixed (hq : 0 < q) (hd : 2 ≤ d) (p : Model q d m ℂ)
    (h : ∀ g, act g p = p) : p = origin q d m hq ℂ := by
  have he := h (twoUnit, fun _ => twoUnit)
  apply Prod.ext
  · apply Point.ext
    · exact fixed_zero (w := 2*q) (by omega) (congrArg (fun r => r.1.x) he)
    · exact fixed_zero (wy_ne q d hq hd) (congrArg (fun r => r.1.y) he)
    · exact fixed_zero (w := q) (by omega) (congrArg (fun r => r.1.z) he)
    · exact fixed_zero (w := 2) (by decide) (congrArg (fun r => r.1.t) he)
  · funext i
    exact fixed_zero (w := 1) (by decide) (by
      rw [χ,zpow_one]
      exact congrArg (fun r => r.2 i) he)

variable (e : Chart q d n m)

theorem generically_free (hq : Odd q) : (action e).GenericallyFree := by
  have h (R S : Type) [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
      (f : R →ₐ[ℂ] S) (p : Space n R) :
      f (freeFunction (chart e p)) = freeFunction (chart e (f ∘ p)) := by
    rw [← map_chart,freeFunction,freeFunction,map_mul,map_mul,map_prod]
    rfl
  obtain ⟨F,hF⟩ := scalar_polynomial (n := n)
    (fun {_} _ _ p => freeFunction (chart e p)) (fun {_ _} _ _ _ _ => h _ _)
  refine ⟨F, ⟨(chart e).symm (testPoint q d m ℂ), ?_⟩, ?_⟩
  · rw [hF, Equiv.apply_symm_apply, test_value]
    exact one_ne_zero
  · intro R _ _ p hu g h he
    rw [hF] at hu
    exact free hq _ hu (by dsimp only at he ⊢; rw [← chart_act, ← chart_act, he])

theorem effective (hq : Odd q) : (action e).Effective := by
  intro R _ _ g h
  let p := testPoint q d m R
  apply free hq p (by rw [show p = _ from rfl, test_value]; exact isUnit_one)
  change act g p = act 1 p
  apply (chart e).symm.injective
  rw [← act_unchart, ← act_unchart, h, Action.identity]

theorem chart_fixed (hq : 0 < q) (hd : 2 ≤ d) {p : Space n ℂ}
    (h : (action e).Fixed p) : chart e p = origin q d m hq ℂ :=
  model_fixed hq hd _ (fun g => by rw [← chart_act,h g])

theorem fixed (hq : 0 < q) (hd : 2 ≤ d) : ∃! p, (action e).Fixed p := by
  refine ⟨(chart e).symm (origin q d m hq ℂ), fun g => ?_, fun p h => ?_⟩
  · rw [act_unchart,origin_fixed]
  · exact (chart e).eq_symm_apply.mpr (chart_fixed e hq hd h)

end KorasRussell.Actions
