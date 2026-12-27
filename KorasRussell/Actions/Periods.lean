module

public import KorasRussell.Actions.Tangent

/-!
# Exact periods of tangent stabilizers

At the unique fixed point the positive exponents of finite stabilizers
of tangent vectors are 1, 2, q and 2q(d−1). This recovers both
parameters, even when the last number alone does not distinguish them.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions
open Torus

variable {q d n m r : ℕ}

theorem diagonal_fixed (g : GroupT m ℂ) (v : Tangent m ℂ) :
    diagonal q d g v = v ↔
      χ g.1 (wy q d) * v.1 0 = v.1 0 ∧ χ g.1 q * v.1 1 = v.1 1 ∧
      χ g.1 2 * v.1 2 = v.1 2 ∧ ∀ i, (g.2 i : ℂ)*v.2 i = v.2 i := by
  constructor
  · intro h
    exact ⟨congrArg (fun z => z.1 0) h,congrArg (fun z => z.1 1) h,
      congrArg (fun z => z.1 2) h, fun i => congrArg (fun z => z.2 i) h⟩
  · rintro ⟨hy,hz,ht,he⟩
    refine Prod.ext ?_ (funext he)
    funext i
    fin_cases i
    · exact hy
    · exact hz
    · exact ht

theorem upper_pos (hq : 3 ≤ q) (hd : 2 ≤ d) : q < 2*q*(d-1) := by
  have hh : 2*q ≤ 2*q*(d-1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem extra_one {v : Tangent m ℂ} (hr : 0 < r)
    (h : ∀ g, diagonal q d g v = v → g^r = 1)
    {g : GroupT m ℂ} (hg : diagonal q d g v = v) :
    g.2 = 1 := by
  funext i
  have hi : v.2 i ≠ 0 := by
    intro hi
    let b : GroupT m ℂ := (1, fun j => if j = i then twoUnit else 1)
    have hb : diagonal q d b v = v := by
      rw [diagonal_fixed]
      refine ⟨by simp [b], by simp [b], by simp [b], ?_⟩
      intro j
      by_cases hj : j = i <;> simp [b,hj,hi]
    have hn' : b.2 i ^ r = 1 := congrArg (fun a => a.2 i) (h b hb)
    exact two_pow_ne hr (by simpa [b] using hn')
  exact Units.ext (mul_right_cancel₀ hi
    ((congrArg (fun z => z.2 i) hg).trans (one_mul _).symm))

theorem chi_y {a : ℂˣ} (hd : 2 ≤ d) (ha : a ^ (2*q*(d-1)) = 1) :
    χ a (wy q d) = 1 := by
  rw [χ,wy_period q d hd,zpow_neg,zpow_natCast,ha,inv_one,Units.val_one]

theorem chi_nat {a : ℂˣ} (ha : a ^ r = 1) : χ a r = 1 := by
  rw [χ,zpow_natCast,ha,Units.val_one]

theorem tangent_upper {v : Tangent m ℂ} (hq : 3 ≤ q) (hd : 2 ≤ d) (hr : 0 < r)
    (h : ∀ g, diagonal q d g v = v → g^r = 1)
    {g : GroupT m ℂ} (hg : diagonal q d g v = v) (hp : IsPrimitiveRoot g r) :
    r = 1 ∨ r = 2 ∨ r = q ∨ r = 2*q*(d-1) := by
  have hex := extra_one hr h hg
  have H (w : ℤ) (x : ℂ) (hw : 0 < w.natAbs) (hv : χ g.1 w * x = x)
      (hne : x ≠ 0) : r ≤ w.natAbs := by
    have hk : g ^ w.natAbs = 1 := by
      apply Prod.ext (weight_period hne hv)
      change g.2 ^ w.natAbs = 1
      rw [hex,one_pow]
    exact Nat.le_of_dvd hw (hp.dvd_of_pow_eq_one _ hk)
  obtain ⟨hy,hz,ht,-⟩ := (diagonal_fixed g v).mp hg
  by_cases ht' : v.1 2 = 0
  · by_cases hz' : v.1 1 = 0
    · by_cases hy' : v.1 0 = 0
      · have hh : diagonal q d (twoUnit,1) v = v := by
          simp [diagonal_fixed,hy',hz',ht']
        exact (two_pow_ne hr (congrArg Prod.fst (h _ hh))).elim
      · have htop : 0 < 2*q*(d-1) := lt_trans (by omega : 0 < q) (upper_pos hq hd)
        obtain ⟨a,ha⟩ := primitive htop
        have hh : diagonal q d (a,1) v = v := by
          simp [diagonal_fixed,hz',ht',chi_y hd ha.pow_eq_one]
        have hle := Nat.le_of_dvd hr (ha.dvd_of_pow_eq_one r (congrArg Prod.fst (h _ hh)))
        have hge := H _ _ (Int.natAbs_pos.mpr (wy_ne q d (by omega) hd)) hy hy'
        rw [wy_period _ _ hd,Int.natAbs_neg,Int.natAbs_natCast] at hge
        exact Or.inr (Or.inr (Or.inr (Nat.le_antisymm hge hle)))
    · obtain ⟨a,ha⟩ := primitive (by omega : 0 < q)
      have hay : a^(2*q*(d-1))=1 := by
        rw [mul_comm 2 q,pow_mul,pow_mul,ha.pow_eq_one,one_pow,one_pow]
      have hh : diagonal q d (a,1) v = v := by
        simp [diagonal_fixed,ht',chi_y hd hay,chi_nat ha.pow_eq_one]
      have hle := Nat.le_of_dvd hr (ha.dvd_of_pow_eq_one r (congrArg Prod.fst (h _ hh)))
      have hge := H (q:ℤ) _ (by omega) hz hz'
      omega
  · have hle := H 2 _ (by decide) ht ht'
    omega

/-- A tangent vector supported at a single nonzero character of the
first factor and at all independent scalings realizes that character's
absolute exponent. -/
theorem period_single (e : Chart q d n m) (hq : 2 ≤ q) (hd : 2 ≤ d)
    (hr : 0 < r) (v : Tangent m ℂ)
    (h : ∀ g : GroupT m ℂ, diagonal q d g v = v ↔ g.1^r = 1 ∧ g.2 = 1) :
    (action e).TangentPeriod r := by
  obtain ⟨a,ha⟩ := primitive hr
  refine (period_iff e hq hd).mpr ⟨hr,v,?_,(a,1),(h _).mpr ⟨ha.pow_eq_one,rfl⟩,primitive_first ha⟩
  intro g hg
  obtain ⟨h₁,h₂⟩ := (h g).mp hg
  apply Prod.ext h₁
  change g.2 ^ r = 1
  rw [h₂,one_pow]

theorem periods (e : Chart q d n m) (ho : Odd q) (hq : 3 ≤ q) (hd : 2 ≤ d) (r : ℕ) :
    (action e).TangentPeriod r ↔ r = 1 ∨ r = 2 ∨ r = q ∨ r = 2*q*(d-1) := by
  have hq' : 2 ≤ q := by omega
  have extras (g : GroupT m ℂ) : (∀ i, g.2 i = 1) ↔ g.2 = 1 :=
    ⟨fun h => funext h,fun h i => by rw [h]; rfl⟩
  constructor
  · intro h
    obtain ⟨hr,v,hh,g,hg,hg'⟩ := (period_iff e hq' hd).mp h
    exact tangent_upper hq hd hr hh hg hg'
  rintro (rfl | rfl | he | rfl)
  · apply period_single e hq' hd (by decide) (![0,1,1],1)
    intro g
    simp [diagonal_fixed,extras]
    constructor
    · rintro ⟨hz,ht,hg⟩
      exact ⟨recover ho (hz.trans (χ.one _).symm) (ht.trans (χ.one _).symm),hg⟩
    · rintro ⟨ha,hb⟩
      simp [ha,hb]
  · apply period_single e hq' hd (by decide) (![0,0,1],1)
    intro g
    simp [diagonal_fixed,extras]
    intro _
    constructor
    · intro h
      exact weight_period (w := 2) (v := 1) one_ne_zero (by rw [mul_one,h])
    · intro h
      simpa using chi_nat h
  · subst r
    apply period_single e hq' hd (by omega) (![0,1,0],1)
    intro g
    simp [diagonal_fixed,extras]
    intro _
    exact ⟨fun h => by
      simpa using weight_period (a := g.1) (w := q) (v := 1) one_ne_zero (by rw [mul_one,h]),
      chi_nat⟩
  · apply period_single e hq' hd (lt_trans (by omega : 0 < q) (upper_pos hq hd)) (![1,0,0],1)
    intro g
    simp [diagonal_fixed,extras]
    intro _
    exact ⟨fun h => by
      simpa only [wy_period q d hd,Int.natAbs_neg,Int.natAbs_natCast] using
        weight_period (a := g.1) (w := wy q d) (v := 1) one_ne_zero (by rw [mul_one,h]),
      chi_y hd⟩

end KorasRussell.Actions
