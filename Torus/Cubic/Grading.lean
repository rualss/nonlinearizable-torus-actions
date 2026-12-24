module

public import Torus.Cubic.Ring

/-! # The initial cubic and the product on the associated graded algebra -/

@[expose] public section
noncomputable section
namespace Torus.Cubic

open MvPolynomial Weight Ring3 Local

def wt : Fin 4 → ℤ := ![-15,-108,24,180]
abbrev Hom (m : ℤ) (b : B) := IsWeightedHomogeneous wt b m
abbrev Low (m : ℤ) (b : B) := Below wt b m
abbrev π (m : ℤ) := piece wt m

theorem hx : Hom (-15) x := isWeightedHomogeneous_X _ _ 0
theorem hy : Hom (-108) y := isWeightedHomogeneous_X _ _ 1
theorem hz : Hom 24 z := isWeightedHomogeneous_X _ _ 2
theorem hu : Hom 180 u := isWeightedHomogeneous_X _ _ 3

theorem hP : Hom 72 P := by
  apply IsWeightedHomogeneous.add
  · exact hy.mul hu
  · exact hz.pow 3

theorem hV : Hom (-36) V := by
  apply IsWeightedHomogeneous.add
  · exact (hx.pow 4).mul hz
  · exact hy.mul hP

theorem hW : Hom 0 W := by
  have hh : Hom (-72) (V^2 + x^4*z*V + x^8*z^2) := by
    apply IsWeightedHomogeneous.add
    · exact (hV.pow 2).add (((hx.pow 4).mul hz).mul hV)
    · exact (hx.pow 8).mul (hz.pow 2)
  exact ((hx.pow 12).mul hu).sub (hP.mul hh)

theorem hM : Hom (-51) M := (hx.mul hV).mul hW

theorem P_ne : P ≠ 0 := by
  intro h
  have he := congrArg (aeval (R := ℂ) (fun _ : Fin 4 => (1:ℂ))) h
  norm_num [P,pp,y,z,u] at he

theorem V_ne : V ≠ 0 := by
  intro h
  have he := congrArg (aeval (R := ℂ) (fun _ : Fin 4 => (1:ℂ))) h
  norm_num [V,vv,pp,x,y,z,u] at he

theorem W_ne : W ≠ 0 := by
  intro h
  have he := congrArg (aeval (R := ℂ) (fun _ : Fin 4 => (1:ℂ))) h
  norm_num [W,ww,vv,pp,x,y,z,u] at he

theorem M_ne : M ≠ 0 := mul_ne_zero (mul_ne_zero xn V_ne) W_ne

variable {m n : ℤ} {b c : B}

/-- A filtered element with the stated image in one specified graded piece. -/
structure Term (m : ℤ) (b c : B) : Prop where
  bound : Low m b
  value : π m b = c

theorem term_mul_aux (hb : Low m b) (hc : Low n c) :
    π (m+n) (b*c) = π m b * π n c := by
  have h : Low (m-1) (b-π m b) := by
    intro i hi
    rw [map_sub]
    have hπ := weightedHomogeneousComponent_isWeightedHomogeneous (w := wt) m b
    by_cases he : i = m
    · subst i
      exact sub_eq_zero.mpr hπ.weightedHomogeneousComponent_same.symm
    · rw [hb i (by omega)]
      exact sub_eq_zero.mpr (hπ.weightedHomogeneousComponent_ne i he).symm
  have hl := h.mul hc (m+n) (by omega)
  rw [sub_mul, map_sub, sub_eq_zero] at hl
  rw [hl, mul_comm, piece_mul (weightedHomogeneousComponent_isWeightedHomogeneous _ b),
      show m+n-m = n by omega, mul_comm]

namespace Term
variable {b' c' : B}

theorem plus (h : Term m b b') (g : Term m c c') : Term m (b+c) (b'+c') :=
  ⟨h.bound.add g.bound,by rw [map_add,h.value,g.value]⟩

theorem times (h : Term m b b') (g : Term n c c') : Term (m+n) (b*c) (b'*c') :=
  ⟨h.bound.mul g.bound, by rw [term_mul_aux h.bound g.bound, h.value, g.value]⟩

theorem change (h : Term m b b') (he : m = n) : Term n b b' := he ▸ h

theorem byHom (h : Hom m b) : Term m b b := ⟨below_hom h,h.weightedHomogeneousComponent_same⟩
end Term

theorem tf : Term (-102) f (M^2) := by
  have h : Term (-102) y 0 := ⟨(below_hom hy).mono (by decide),
    hy.weightedHomogeneousComponent_ne _ (by decide)⟩
  simpa only [zero_add,f] using h.plus (Term.byHom (hM.pow 2))

variable {r : B}

structure Bound (m : ℤ) (p : Ring3 r) : Prop where
  a : Low m p.a
  b : Low (m+34) p.b
  c : Low (m+68) p.c

structure Pure (m : ℤ) (p : Ring3 r) : Prop where
  a : Hom m p.a
  b : Hom (m+34) p.b
  c : Hom (m+68) p.c

def proj (m : ℤ) : Ring3 r →ₗ[ℂ] Gr where
  toFun p := ⟨π m p.a,π (m+34) p.b,π (m+68) p.c⟩
  map_add' _ _ := by apply Ring3.ext <;> simp
  map_smul' s p := by
    change _ = s • _
    rw [Ring3.smul_eq, Ring3.smul_eq]
    apply Ring3.ext <;> simp

@[simp] theorem proj_a (p : Ring3 r) : (proj m p).a = π m p.a := rfl
@[simp] theorem proj_b (p : Ring3 r) : (proj m p).b = π (m+34) p.b := rfl
@[simp] theorem proj_c (p : Ring3 r) : (proj m p).c = π (m+68) p.c := rfl

theorem pure_proj (m : ℤ) (p : Ring3 r) : Pure m (proj m p) :=
  ⟨weightedHomogeneousComponent_isWeightedHomogeneous _ _,
   weightedHomogeneousComponent_isWeightedHomogeneous _ _,
   weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩

variable {p q : Ring3 r}
theorem Pure.bound (h : Pure m p) : Bound m p :=
  ⟨below_hom h.a,below_hom h.b,below_hom h.c⟩

theorem Pure.off (h : Pure m p) (hne : n ≠ m) : proj n p = 0 :=
  Ring3.ext (h.a.weightedHomogeneousComponent_ne n hne)
    (h.b.weightedHomogeneousComponent_ne _ (by omega))
    (h.c.weightedHomogeneousComponent_ne _ (by omega))

theorem Pure.same {g : Gr} (h : Pure m g) : proj m g = g :=
  Ring3.ext h.a.weightedHomogeneousComponent_same h.b.weightedHomogeneousComponent_same
    h.c.weightedHomogeneousComponent_same

theorem Bound.above (h : Bound m p) (hn : m < n) : proj n p = 0 :=
  Ring3.ext (h.a _ hn) (h.b _ (by omega)) (h.c _ (by omega))

theorem Bound.zero (m : ℤ) : Bound m (0 : Ring3 r) :=
  ⟨fun _ _ => map_zero _, fun _ _ => map_zero _, fun _ _ => map_zero _⟩

theorem Bound.add (hp : Bound m p) (hq : Bound m q) : Bound m (p+q) :=
  ⟨hp.a.add hq.a,hp.b.add hq.b,hp.c.add hq.c⟩

theorem Bound.sub (hp : Bound m p) (hq : Bound m q) : Bound m (p-q) := by
  rw [sub_eq_add_neg]
  constructor
  · rw [add_a,neg_a,← sub_eq_add_neg]; exact hp.a.sub hq.a
  · rw [add_b,neg_b,← sub_eq_add_neg]; exact hp.b.sub hq.b
  · rw [add_c,neg_c,← sub_eq_add_neg]; exact hp.c.sub hq.c

theorem Bound.mono (hp : Bound m p) (h : m ≤ n) : Bound n p :=
  ⟨hp.a.mono h,hp.b.mono (by omega),hp.c.mono (by omega)⟩

theorem Bound.lower (hp : Bound m p) (h : proj m p = 0) : Bound (m-1) p := by
  constructor
  · intro k hk
    by_cases he : k = m
    · subst k; exact congrArg Ring3.a h
    · exact hp.a _ (by omega)
  · intro k hk
    by_cases he : k = m+34
    · subst k; exact congrArg Ring3.b h
    · exact hp.b _ (by omega)
  · intro k hk
    by_cases he : k = m+68
    · subst k; exact congrArg Ring3.c h
    · exact hp.c _ (by omega)

/-- Multiplication of leading terms reduces t³ to M², including at a
level where one of the symbols vanishes. -/
theorem product (hr : Term (-102) r (M^2)) (hp : Bound m p) (hq : Bound n q) :
    Bound (m+n) (p*q) ∧ proj (m+n) (p*q) = proj m p * proj n q := by
  have a : Term m p.a (proj m p).a := ⟨hp.a,rfl⟩
  have b : Term (m+34) p.b (proj m p).b := ⟨hp.b,rfl⟩
  have c : Term (m+68) p.c (proj m p).c := ⟨hp.c,rfl⟩
  have d : Term n q.a (proj n q).a := ⟨hq.a,rfl⟩
  have e : Term (n+34) q.b (proj n q).b := ⟨hq.b,rfl⟩
  have g : Term (n+68) q.c (proj n q).c := ⟨hq.c,rfl⟩
  have h₀ : Term (m+n) (p*q).a (proj m p * proj n q).a :=
    (a.times d).plus ((hr.times ((b.times g).plus ((c.times e).change (by omega)))).change (by omega))
  have h₁ : Term (m+n+34) (p*q).b (proj m p * proj n q).b :=
    (((a.times e).change (show m+(n+34) = m+n+34 by omega)).plus ((b.times d).change (by omega))).plus
      ((hr.times (c.times g)).change (by omega))
  have h₂ : Term (m+n+68) (p*q).c (proj m p * proj n q).c :=
    (((a.times g).change (show m+(n+68) = m+n+68 by omega)).plus ((b.times e).change (by omega))).plus
      ((c.times d).change (by omega))
  exact ⟨⟨h₀.bound,h₁.bound,h₂.bound⟩,Ring3.ext h₀.value h₁.value h₂.value⟩

theorem hom_mod_three (h : Hom m b) (hn : b ≠ 0) : 3 ∣ m := by
  obtain ⟨d,hd⟩ : ∃ d, b.coeff d ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.ext _ _ (fun i => h i))
  rw [← h hd]
  clear hd
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact dvd_add ha hb
  | single i k =>
    rw [Finsupp.weight_single, nsmul_eq_mul]
    exact dvd_mul_of_dvd_right (by fin_cases i <;> decide) _

theorem pure_cases (h : Pure m p) :
    (p.b = 0 ∧ p.c = 0) ∨ (p.a = 0 ∧ p.c = 0) ∨ (p.a = 0 ∧ p.b = 0) := by
  have ha := hom_mod_three h.a
  have hb := hom_mod_three h.b
  have hc := hom_mod_three h.c
  by_cases he : p.a = 0
  · by_cases hf : p.b = 0
    · exact .inr (.inr ⟨he,hf⟩)
    · exact .inr (.inl ⟨he,by by_contra hg; specialize hb hf; specialize hc hg; omega⟩)
  · specialize ha he
    exact .inl ⟨by by_contra hf; specialize hb hf; omega,by by_contra hf; specialize hc hf; omega⟩

theorem pure_mul_ne {p q : Gr} (hp : Pure m p) (hq : Pure n q) (h : p ≠ 0) (k : q ≠ 0) :
    p*q ≠ 0 := by
  have h₀ : p.a ≠ 0 ∨ p.b ≠ 0 ∨ p.c ≠ 0 := by
    by_contra! H; exact h (Ring3.ext H.1 H.2.1 H.2.2)
  have k₀ : q.a ≠ 0 ∨ q.b ≠ 0 ∨ q.c ≠ 0 := by
    by_contra! H; exact k (Ring3.ext H.1 H.2.1 H.2.2)
  intro he
  have h₁ := congrArg Ring3.a he
  have h₂ := congrArg Ring3.b he
  have h₃ := congrArg Ring3.c he
  rcases pure_cases hp with ⟨b₁,c₁⟩|⟨b₁,c₁⟩|⟨b₁,c₁⟩ <;>
    rcases pure_cases hq with ⟨b₂,c₂⟩|⟨b₂,c₂⟩|⟨b₂,c₂⟩ <;>
      simp only [mul_a,mul_b,mul_c,b₁,c₁,b₂,c₂,ne_eq,not_true_eq_false,or_false,false_or,
        zero_mul,mul_zero,zero_add,add_zero,zero_a,zero_b,zero_c] at h₀ k₀ h₁ h₂ h₃ <;>
      simp_all only [mul_eq_zero, pow_ne_zero 2 M_ne, or_false]

theorem proj_finite (p : Ring3 r) : Function.HasFiniteSupport (fun m => proj m p) := by
  let s := levels wt p.a ∪ ((levels wt p.b).image (· - 34)) ∪ ((levels wt p.c).image (· - 68))
  apply s.finite_toSet.subset
  intro i hi
  by_contra hs
  simp [s] at hs
  apply hi
  apply Ring3.ext
  · exact hs.1
  · by_contra he
    exact hs.2.1 (i+34) he (by omega)
  · by_contra he
    exact hs.2.2 (i+68) he (by omega)

theorem top (h : p ≠ 0) : ∃ m, Bound m p ∧ proj m p ≠ 0 := by
  let s := (proj_finite p).toFinset
  have hs (i) : i ∈ s ↔ proj i p ≠ 0 := Set.Finite.mem_toFinset _
  have hn : s.Nonempty := by
    by_contra he
    have H (i) : proj i p = 0 := by
      by_contra hg
      exact he ⟨i,(hs i).mpr hg⟩
    apply h
    apply Ring3.ext
    · by_contra ha
      obtain ⟨i,_,hi⟩ := has_top wt (show p.a ≠ 0 from ha)
      exact hi (congrArg Ring3.a (H i))
    · by_contra hb
      obtain ⟨i,_,hi⟩ := has_top wt (show p.b ≠ 0 from hb)
      exact hi (by simpa using congrArg Ring3.b (H (i-34)))
    · by_contra hc
      obtain ⟨i,_,hi⟩ := has_top wt (show p.c ≠ 0 from hc)
      exact hi (by simpa using congrArg Ring3.c (H (i-68)))
  have H (i) (hi : s.max' hn < i) : proj i p = 0 := by
    by_contra he
    exact hi.not_ge (s.le_max' i ((hs i).mpr he))
  refine ⟨_,⟨?_,?_,?_⟩,(hs _).mp (s.max'_mem hn)⟩
  · exact fun i hi => congrArg Ring3.a (H i hi)
  · exact fun i hi => by simpa using congrArg Ring3.b (H (i-34) (by omega))
  · exact fun i hi => by simpa using congrArg Ring3.c (H (i-68) (by omega))

theorem domain (hr : Term (-102) r (M^2)) : IsDomain (Ring3 r) := by
  let : NoZeroDivisors (Ring3 r) := ⟨by
    intro p q hpq
    by_cases h : p = 0
    · exact Or.inl h
    right
    by_contra k
    obtain ⟨m,hm,hm'⟩ := top h
    obtain ⟨n,hn,hn'⟩ := top k
    exact pure_mul_ne (pure_proj m p) (pure_proj n q) hm' hn'
      (by rw [← (product hr hm hn).2,hpq,map_zero])⟩
  exact NoZeroDivisors.to_isDomain _

theorem tg : Term (-102) (M^2) (M^2) := Term.byHom (hM.pow 2)
instance : IsDomain Gr := domain tg
instance : IsDomain A := domain tf

end Torus.Cubic
