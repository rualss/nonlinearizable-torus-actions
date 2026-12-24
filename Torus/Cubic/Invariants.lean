module

public import Torus.Cubic.Leading
public import Torus.Special

/-! # The invariants on the base of the initial cubic -/

@[expose] public section
noncomputable section
namespace Torus.Cubic
open Local MvPolynomial Ring3

def sub (b : B) : B →ₐ[ℂ] B := aeval ![x,b,V,W]

@[simp] theorem sub_x (b : B) : sub b x = x := aeval_X _ _
@[simp] theorem sub_y (b : B) : sub b y = b := aeval_X _ _
@[simp] theorem sub_z (b : B) : sub b z = V := aeval_X _ _
@[simp] theorem sub_u (b : B) : sub b u = W := aeval_X _ _

theorem clear (a : B) : Cleared (sub y).range a := by
  let S := (sub y).range
  have h₀ : x ∈ S := ⟨x,sub_x _⟩
  have h₁ := Cleared.of_mem (S := S) (a := y) ⟨y,sub_y _⟩
  have h₂ := Cleared.of_mem (S := S) (a := V) ⟨z,sub_z _⟩
  have h₃ := Cleared.of_mem (S := S) (a := W) ⟨u,sub_u _⟩
  have h₄ : Cleared S P := by
    apply Cleared.cancel (n := 12)
    rw [← relation]
    exact Cleared.add h₀ (h₁.mul h₃) (h₂.pow 3)
  have h₅ : Cleared S z := by
    apply Cleared.cancel (n := 4)
    rw [show x^4*z = V-y*P by unfold V vv P; ring]
    exact Cleared.sub h₀ h₂ (h₁.mul h₄)
  have h₆ : Cleared S u := by
    apply Cleared.cancel (n := 12)
    let hx := Cleared.of_mem h₀
    rw [show x^12*u = W+P*(V^2+x^4*z*V+x^8*z^2) by unfold W ww V P; ring]
    exact Cleared.add h₀ h₃ (h₄.mul (Cleared.add h₀
      (Cleared.add h₀ (h₂.pow 2) (((hx.pow 4).mul h₅).mul h₂)) ((hx.pow 8).mul (h₅.pow 2))))
  induction a using MvPolynomial.induction_on with
  | C c => exact Cleared.of_mem (S.algebraMap_mem c)
  | add _ _ h k => exact Cleared.add h₀ h k
  | mul_X _ i h =>
    apply h.mul
    fin_cases i
    · exact Cleared.of_mem h₀
    · exact h₁
    · exact h₅
    · exact h₆

theorem difference (q : B) : y ∣ sub y q - sub 0 q := by
  induction q using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, AlgHom.commutes, AlgHom.commutes, sub_self]; exact dvd_zero _
  | add a b ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add ha hb
  | mul_X a i ha =>
    have h : y ∣ sub y (X i) - sub 0 (X i) := by
      fin_cases i <;> simp [sub]
    rw [map_mul,map_mul]
    convert dvd_add (dvd_mul_of_dvd_left ha (sub y (X i)))
      (dvd_mul_of_dvd_right h (sub 0 a)) using 1
    ring

def eraseY : B →ₐ[ℂ] B := aeval ![x,0,z,u]

theorem sub_erase : (sub 0).comp eraseY = sub 0 := by
  apply Local.ext
  · rw [AlgHom.comp_apply, show eraseY x = x from aeval_X _ _]
  · rw [AlgHom.comp_apply, show eraseY y = 0 from aeval_X _ _, map_zero,sub_y]
  · rw [AlgHom.comp_apply, show eraseY z = z from aeval_X _ _]
  · rw [AlgHom.comp_apply, show eraseY u = u from aeval_X _ _]

/-- At x = 0, V = yP and W = −y²P³. Substituting y = −z³/u and
P = −u/z² gives the rational inverse, proving algebraic independence. -/
theorem cancelled {q : B} (h : ε (sub 0 q) = 0) : x ∣ eraseY q := by
  let Y' := -(ι z)^3 / ι u
  let P' := -(ι u) / (ι z)^2
  let g : B →ₐ[ℂ] K := aeval ![0,Y',0,P'/Y']
  have gy : g y = Y' := aeval_X _ _
  have gz : g z = 0 := aeval_X _ _
  have gu : g u = P'/Y' := aeval_X _ _
  have nz := (map_ne_zero_iff ι ι_inj).mpr zn
  have nu := (map_ne_zero_iff ι ι_inj).mpr un
  have ny : Y' ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ nz)) nu
  have gp : g (ε P) = P' := by
    simp [P,pp,gy,gz,gu,mul_div_cancel₀ _ ny]
  have gv : g (ε V) = ι z := by
    change g (ε (x^4*z+y*P)) = _
    rw [map_add,map_mul,map_mul,map_pow,εx,εy,zero_pow (by decide : 4 ≠ 0),
      zero_mul,zero_add,map_mul,gy,gp]
    dsimp only [Y',P']
    field_simp
  have gw : g (ε W) = ι u := by
    have hh := congrArg (g.comp ε) relation
    simp only [AlgHom.comp_apply,map_add,map_mul,map_pow,εx,εy,gy,gv,map_zero,
      zero_pow (by decide : 12 ≠ 0),zero_mul] at hh
    apply mul_left_cancel₀ ny
    rw [eq_neg_of_add_eq_zero_left hh]
    exact (div_mul_cancel₀ _ nu).symm
  have he : g.comp (ε.comp (sub 0)) = ι.comp (ε.comp eraseY) := by
    apply Local.ext
    · simp [show eraseY x = x from aeval_X _ _]
    · simp [show eraseY y = 0 from aeval_X _ _]
    · simp [show eraseY z = z from aeval_X _ _,gv]
    · simp [show eraseY u = u from aeval_X _ _,gw]
  have hq : ε (eraseY q) = 0 := ι_inj (by
    have H := DFunLike.congr_fun he q
    simpa [h] using H.symm)
  simpa only [hq,sub_zero] using mod_x (eraseY q)

theorem saturated {b : B} {n : ℕ} (h : x^n*b ∈ (sub 0).range) : b ∈ (sub 0).range := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    obtain ⟨q,hq⟩ := h
    change sub 0 q = _ at hq
    have hx : ε (sub 0 q) = 0 := by simp [hq]
    obtain ⟨r,hr⟩ := cancelled hx
    have h' : sub 0 (eraseY q) = sub 0 q := DFunLike.congr_fun sub_erase q
    rw [hr,hq,map_mul,sub_x,pow_succ',mul_assoc] at h'
    exact ih ⟨r,mul_left_cancel₀ xn h'⟩

abbrev I := incl (M^2)
abbrev τ := t (M^2)

theorem I_ne {a : B} (h : a ≠ 0) : I a ≠ 0 := (map_ne_zero_iff _ (inj _)).mpr h

structure Kills (E : Diff Gr) : Prop where
  x : E (I Local.x) = 0
  V : E (I Cubic.V) = 0
  W : E (I Cubic.W) = 0
  t : E τ = 0

variable {E : Diff Gr}

theorem Kills.subst (h : Kills E) {b : B} (hb : E (I b) = 0) (q : B) :
    E (I (sub b q)) = 0 := by
  have H (i) : E (I (sub b (X i))) = 0 := by
    fin_cases i
    · change E (I (sub b Local.x)) = 0; rw [sub_x,h.x]
    · change E (I (sub b y)) = 0; rw [sub_y,hb]
    · change E (I (sub b z)) = 0; rw [sub_z,h.V]
    · change E (I (sub b u)) = 0; rw [sub_u,h.W]
  induction q using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq,AlgHom.commutes,AlgHom.commutes,Derivation.map_algebraMap]
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb,add_zero]
  | mul_X a i ha => rw [map_mul,map_mul,Diff.prod,ha,H,zero_mul,mul_zero,add_zero]

theorem Kills.dy (h : Kills E) (hne : E ≠ 0) : E (I y) ≠ 0 := by
  intro hy
  have H (b : B) : E (I b) = 0 := by
    obtain ⟨n,q,hq⟩ := clear b
    change sub y q = Local.x^n*b at hq
    have hh := h.subst hy q
    rw [hq,map_mul,map_pow,Diff.prod,Derivation.leibniz_pow,h.x] at hh
    simpa [pow_ne_zero n (I_ne xn),I_ne xn] using hh
  apply hne
  apply Derivation.ext
  intro a
  change E a = 0
  rw [← a.normal]
  simp only [map_add,Diff.prod,H,h.t,Derivation.leibniz_pow,smul_zero,mul_zero,zero_mul,add_zero]

/-- Instead of a partial derivative computation, subtract the constant term
in y. A nonzero difference would force y into the factorially closed kernel. -/
theorem Kills.base (h : Kills E) (hd : LocNil E) (hne : E ≠ 0)
    {b : B} (hb : E (I b) = 0) : b ∈ (sub 0).range := by
  obtain ⟨n,q,hq⟩ := clear b
  change sub y q = Local.x^n*b at hq
  have he : E (I (sub y q - sub 0 q)) = 0 := by
    rw [map_sub,map_sub,h.subst (by rw [map_zero,map_zero] : E (I 0) = 0),hq,map_mul,
      map_pow,Diff.prod,Derivation.leibniz_pow,h.x,hb]
    simp
  have heq : sub y q - sub 0 q = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := difference q
    rw [ha,map_mul] at he
    rw [ha] at hn
    exact h.dy hne (hd.factors (I_ne yn) (I_ne (right_ne_zero_of_mul hn)) he).1
  apply saturated (n := n)
  exact ⟨q,(sub_eq_zero.mp heq).symm.trans hq⟩

end Torus.Cubic
