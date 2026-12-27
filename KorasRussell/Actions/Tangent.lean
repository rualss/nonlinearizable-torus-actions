module

public import KorasRussell.Actions.Conjugacy
public import Mathlib.Algebra.DualNumber

/-!
# Tangent characters on the weighted hypersurface

The coordinates of a tangent vector at the origin are y,z,t and
the extra coordinates. The linear part of the relation kills x.
We calculate the action over all complex algebras using dual numbers.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus TrivSqZeroExt DualNumber

variable {q d n m : ℕ} {R : Type} [CommRing R]

abbrev Tangent (m : ℕ) (R : Type) := (Fin 3 → R) × (Fin m → R)

theorem order_two {l : ℕ} (hl : 2 ≤ l) (x : R) : (inr x : R[ε])^l = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [pow_add,sq,inr_mul_inr,zero_mul]

def infinitesimal (hq : 2 ≤ q) (hd : 2 ≤ d) (v : Tangent m R) : Model q d m R[ε] :=
  (⟨0,inr (v.1 0),inr (v.1 1),inr (v.1 2),by
    rw [zero_pow (by omega : d ≠ 0),zero_mul,order_two hq,sq,inr_mul_inr]
    simp⟩,fun i => inr (v.2 i))

def read (p : Model q d m R[ε]) : Tangent m R :=
  (![p.1.y.snd,p.1.z.snd,p.1.t.snd],snd ∘ p.2)

theorem read_inf (hq : 2 ≤ q) (hd : 2 ≤ d) (v : Tangent m R) :
    read (infinitesimal hq hd v) = v := by
  apply Prod.ext
  · funext i; fin_cases i <;> rfl
  · rfl

def diagonal (q d : ℕ) (g : GroupT m R) (v : Tangent m R) : Tangent m R :=
  (![χ g.1 (wy q d) * v.1 0, χ g.1 q * v.1 1, χ g.1 2 * v.1 2],
    fun i => (g.2 i : R) * v.2 i)

variable [Algebra ℂ R]

abbrev residue (R : Type) [CommRing R] [Algebra ℂ R] := fstHom ℂ R R

theorem inf_zero (hq : 2 ≤ q) (hd : 2 ≤ d) (v : Tangent m R) :
    mapModel (residue R) (infinitesimal hq hd v) = origin q d m (by omega) R := rfl

theorem from_zero (hq : 2 ≤ q) (hd : 2 ≤ d) {p : Model q d m R[ε]}
    (hp : mapModel (residue R) p = origin q d m (by omega) R) :
    infinitesimal hq hd (read p) = p := by
  have H (z : R[ε]) (h : z.fst = 0) : inr z.snd = z := TrivSqZeroExt.ext h.symm rfl
  have hx : p.1.x.fst = 0 := congrArg (fun r => r.1.x) hp
  have hy : p.1.y.fst = 0 := congrArg (fun r => r.1.y) hp
  have hz : p.1.z.fst = 0 := congrArg (fun r => r.1.z) hp
  have ht : p.1.t.fst = 0 := congrArg (fun r => r.1.t) hp
  have hx' : 0 = p.1.x := by
    have he := p.1.eqn
    rw [← H _ hx, ← H _ hz, ← H _ ht, order_two hd, zero_mul,
      order_two hq, sq, inr_mul_inr, add_zero, add_zero, add_zero, H _ hx] at he
    exact he.symm
  exact Prod.ext (Point.ext hx' (H _ hy) (H _ hz) (H _ ht))
    (funext fun i => H _ (congrArg (fun r => r.2 i) hp))

theorem tangent_weights (hq : 2 ≤ q) (hd : 2 ≤ d) (g : GroupT m R) (v : Tangent m R) :
    act (groupMap (inlAlgHom ℂ R R) g) (infinitesimal hq hd v) =
      infinitesimal hq hd (diagonal q d g v) := by
  have H (l : ℤ) (x : R) :
      χ (groupMap (inlAlgHom ℂ R R) g).1 l * inr x = inr (χ g.1 l * x) := by
    unfold groupMap
    rw [← χ.map]
    exact inl_mul_inr _ _
  apply Prod.ext
  · exact Point.ext (mul_zero _) (H _ _) (H _ _) (H _ _)
  · funext i
    exact inl_mul_inr _ _

theorem tangent_fixed (hq : 2 ≤ q) (hd : 2 ≤ d) (g : GroupT m ℂ) (v : Tangent m ℂ) :
    act (constant ℂ[ε] g) (infinitesimal hq hd v) = infinitesimal hq hd v ↔
      diagonal q d g v = v := by
  have hg : constant ℂ[ε] g = groupMap (inlAlgHom ℂ ℂ ℂ) g :=
    Prod.ext (Units.ext rfl) (funext fun _ => Units.ext rfl)
  rw [hg,tangent_weights]
  exact ⟨fun h => by simpa only [read_inf] using congrArg read h,
    fun h => congrArg (infinitesimal hq hd) h⟩

/-- A tangent stabilizer of exponent r containing an element of order r. -/
def Action.TangentPeriod (A : Action n m) (r : ℕ) : Prop :=
  0 < r ∧ ∃ p : Space n ℂ[ε], A.Fixed (residue ℂ ∘ p) ∧
    (∀ g : GroupT m ℂ, A.act (constant ℂ[ε] g) p = p → g^r = 1) ∧
    ∃ g : GroupT m ℂ, A.act (constant ℂ[ε] g) p = p ∧ IsPrimitiveRoot g r

theorem Action.Conjugate.transfer {A B : Action n m} (h : A.Conjugate B) {r : ℕ} :
    A.TangentPeriod r → B.TangentPeriod r := by
  obtain ⟨J,α,hJ⟩ := h
  rintro ⟨hr,p,hp,hq,g,hg,hg'⟩
  have he (a : GroupT m ℂ) := extend_equivariance J a (α a) (hJ a) p
  refine ⟨hr,J.app p,?_,?_,α g,(he g).symm.trans (congrArg J.app hg), ?_⟩
  · intro b
    obtain ⟨a,rfl⟩ := α.surjective b
    rw [J.natural,← hJ,hp a]
  · intro b hb
    obtain ⟨a,rfl⟩ := α.surjective b
    rw [← he, Equiv.apply_eq_iff_eq] at hb
    rw [← map_pow,hq a hb,map_one]
  · exact ⟨by rw [← map_pow,hg'.pow_eq_one,map_one],
      fun k hk => hg'.dvd_of_pow_eq_one k (α.injective (by rw [map_pow,hk,map_one]))⟩

theorem period_iff (e : Chart q d n m) (hq : 2 ≤ q) (hd : 2 ≤ d) {r : ℕ} :
    (action e).TangentPeriod r ↔
    0 < r ∧ ∃ v : Tangent m ℂ,
      (∀ g, diagonal q d g v = v → g^r = 1) ∧
      ∃ g, diagonal q d g v = v ∧ IsPrimitiveRoot g r := by
  have H (p : Space n ℂ[ε]) (v : Tangent m ℂ) (hp : chart e p = infinitesimal hq hd v)
      (g : GroupT m ℂ) : (action e).act (constant ℂ[ε] g) p = p ↔ diagonal q d g v = v := by
    rw [← (chart e).injective.eq_iff,chart_act,hp,tangent_fixed]
  constructor
  · rintro ⟨hr,p,hp,ha,g,hg,hg'⟩
    have he := chart_fixed e (by omega) hd hp
    rw [← map_chart] at he
    have h := H p _ (from_zero hq hd he).symm
    exact ⟨hr,_,fun b hb => ha b ((h b).mpr hb),g,(h g).mp hg,hg'⟩
  · rintro ⟨hr,v,ha,g,hg,hg'⟩
    let p := (chart e).symm (infinitesimal hq hd v)
    have h := H p v ((chart e).apply_symm_apply _)
    refine ⟨hr,p,?_,fun b hb => ha b ((h b).mp hb),g,(h g).mpr hg,hg'⟩
    intro b
    apply (chart e).injective
    rw [chart_act,← map_chart,show chart e p = _ from (chart e).apply_symm_apply _,
      inf_zero,origin_fixed]

end KorasRussell.Actions
