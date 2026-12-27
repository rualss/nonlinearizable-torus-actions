module

public import KorasRussell.Transport.Higher

/-!
# The polynomial path of the lower shear

An element of the algebra generated at the centre is lifted to a
polynomial in the moving arguments. The second term is obtained from
the exact division of the mismatch by the path variable.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Jet Polynomial Quadric Perturbation Approx

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  {p : Surface R} {L : Subalgebra k R} {t s : R}

/-- The coefficient of the lower shear must be accessible using the
upper-right entry, the two free variables and the punctured line. -/
def AllowedLower (k : Type*) [CommRing k] [Algebra k R] (t s : R) (a u w f : R[X]) : Prop :=
  ∀ n : ℕ, ∀ S : Subalgebra k R, t ∈ S → s ∈ S → eval (t^n) a ∈ S →
    eval (t^n) u ∈ S → eval (t^n) w ∈ S → eval (t^n) f ∈ S

theorem visible_path {a u w : R[X]} (hp : Contains L p) (ht : t ∈ L) (hs : s ∈ L)
    (ha : Controlled L p a) (hu : Controlled L p u) (hw : Controlled L p w)
    {c : R} (hc : c ∈ visible k t s (eval 0 a) (eval 0 u) (eval 0 w)) :
    ∃ f : R[X], eval 0 f = c ∧ Controlled L p f ∧ AllowedLower k t s a u w f := by
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨C x, eval_C, Controlled.const hp ht, fun _ _ ht _ _ _ _ => by rwa [eval_C]⟩
    · exact ⟨C x, eval_C, Controlled.const hp hs, fun _ _ _ hs _ _ _ => by rwa [eval_C]⟩
    · exact ⟨a, rfl, ha, fun _ _ _ _ ha _ _ => ha⟩
    · exact ⟨u, rfl, hu, fun _ _ _ _ _ hu _ => hu⟩
    · exact ⟨w, rfl, hw, fun _ _ _ _ _ _ hw => hw⟩
  | algebraMap c =>
    exact ⟨C _, eval_C, Controlled.const hp (L.algebraMap_mem _),
      fun _ S _ _ _ _ _ => by rw [eval_C]; exact S.algebraMap_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨f,hf,hf',H⟩ := hx
    obtain ⟨g,hg,hg',G⟩ := hy
    refine ⟨f+g, by rw [eval_add,hf,hg], hf'.add hg', ?_⟩
    intro n S a b c d e
    rw [eval_add]
    exact S.add_mem (H n S a b c d e) (G n S a b c d e)
  | mul x y _ _ hx hy =>
    obtain ⟨f,hf,hf',H⟩ := hx
    obtain ⟨g,hg,hg',G⟩ := hy
    refine ⟨f*g, by rw [eval_mul,hf,hg], hf'.mul hg', ?_⟩
    intro n S a b c d e
    rw [eval_mul]
    exact S.mul_mem (H n S a b c d e) (G n S a b c d e)

theorem tail_allowed (P : Powers) (ht : t*s=1) (a u w : R[X]) (n : ℕ)
    (he : eval 0 (mismatch (C (t^P.m)) (C (t^P.e)) u w a) = 0) :
    AllowedLower k t s a u w
      (C (multiplierK P t s n)*w^n*(mismatch (C (t^P.m)) (C (t^P.e)) u w a).divX) := by
  intro i S hT hS ha hu hw
  rw [eval_mul, eval_mul, eval_C, eval_pow, tail_at _ he (powers_unit (mul_comm s t |>.trans ht) i)]
  refine S.mul_mem (S.mul_mem (multiplierK_mem hT hS P n) (S.pow_mem hw n))
    (S.mul_mem (S.pow_mem hS _) ?_)
  simp only [mismatch,eval_mul,eval_C,eval_pow,eval_sub]
  exact S.sub_mem (S.sub_mem (S.mul_mem hu ha) (S.mul_mem (S.pow_mem hT _) (S.pow_mem hu 2)))
    (S.mul_mem (S.pow_mem hw 2) (S.pow_mem (S.sub_mem hw (S.pow_mem hT _)) 2))

/-- The tuple of scalar paths and the first coefficient condition. -/
structure Input (L : Subalgebra k R) (p : Surface R) (P : Powers) (t s : R) where
  a : R
  z : R
  r : R
  v : R
  ha : a ∈ L
  hz : z ∈ L
  hr : r ∈ L
  hv : v ∈ L
  slope : Perturbation p (t^P.e) (p.y*(s^P.e)^2+a) z

variable {P : Powers}

namespace Input
variable (I : Input L p P t s)

def ξ := p.y*(s^P.e)^2+I.a
def u := path p.x I.ξ I.r
def w := path p.z I.z I.v
def matrix := first p (t^P.m) (t^P.e) (s^P.e) I.ξ I.z I.r I.v
def discrepancy := error p (t^P.m) (t^P.e) (s^P.e) I.ξ I.z I.r I.v

theorem simple_ξ (h : Contains L p) (hs : s ∈ L) : Simple L p I.ξ :=
  (h.simple_y.mul (L.pow_mem (L.pow_mem hs _) _)).add (h.simple I.ha)

theorem control_u (h : Contains L p) (hs : s ∈ L) : Controlled L p I.u :=
  ⟨by rw [u,head_path]; exact h.x, by rw [u,dot_path]; exact I.simple_ξ h hs⟩

theorem control_w (h : Contains L p) : Controlled L p I.w :=
  ⟨by rw [w,head_path]; exact h.z, by rw [w,dot_path]; exact h.simple I.hz⟩

theorem control_matrix (h : Contains L p) (ht : t ∈ L) (hs : s ∈ L) :
    MatrixControl L p I.matrix :=
  controlled_first h (L.pow_mem ht _) (L.pow_mem ht _) (L.pow_mem hs _) I.ha I.hz I.hr I.hv I.slope

theorem head_matrix (ht : t*s=1) :
    I.matrix.map (evalRingHom 0) = p.patch.N (t^P.m) (t^P.e) p.patch.v :=
  I.slope.eval_first (powers_unit ht P.e) _ _ _

theorem head_discrepancy (ht : t*s=1) : eval 0 I.discrepancy = 0 :=
  I.slope.error_zero (powers_unit ht P.e) _ _ _

theorem control_discrepancy (h : Contains L p) (ht : t ∈ L) (hs : s ∈ L) :
    Pole L p.z 9 I.discrepancy :=
  pole_error h (L.pow_mem ht _) (L.pow_mem ht _) (L.pow_mem hs _) (I.simple_ξ h hs)
    I.hz I.hr I.hv

end Input

/-- The order and both perturbation vectors have now been chosen.
The entire lower shear is polynomial along the deformation. -/
theorem Submodel.choose_input [CharZero k] {M : Parameter k R} {N : Parameter k L}
    {q : Patch L} (H : Submodel M p.patch L N q) (P : Powers) :
    ∃ (I : Input L p P M.t M.s) (f : R[X]),
      eval 0 f = p.patch.shear (M.t^P.e) (M.s^P.e) ∧ Controlled L p f ∧
      AllowedLower k M.t M.s I.matrix.x I.u I.w f := by
  let b := M.t^P.e
  let bi := M.s^P.e
  have ht := H.t_mem
  have hs := H.s_mem
  have hb : b*bi = 1 := powers_unit M.ts _
  obtain ⟨a,ha,ζ,hζ,h⟩ := H.contains.choose_slope hb (half_eq k R)
    (L.pow_mem ht _) (L.pow_mem hs _) (L.algebraMap_mem _)
  have hp : Perturbation p b (p.y*bi^2+a) ζ := ⟨h⟩
  obtain ⟨n,hn,c,hc,r,hr,v,hv,he⟩ := H.choose_second P ha hζ hp
  let I : Input L p P M.t M.s := ⟨a,ζ,r,v,ha,hζ,hr,hv,hp⟩
  have h₀ : eval 0 I.matrix.x = (p.patch.N (M.t^P.m) b p.patch.v).x :=
    congrArg Frame.x (I.head_matrix M.ts)
  have hvc : c ∈ visible k M.t M.s (eval 0 I.matrix.x) (eval 0 I.u) (eval 0 I.w) := by
    rw [h₀,Input.u,Input.w,head_path,head_path]
    exact hc
  obtain ⟨g,hg,hg',hg''⟩ := visible_path H.contains ht hs
    (I.control_matrix H.contains ht hs).x (I.control_u H.contains hs) (I.control_w H.contains) hvc
  let f := C (multiplierK P M.t M.s n) * I.w^n * I.discrepancy.divX
  have hf : Controlled L p f := controlled_tail hn H.contains (multiplierK_mem ht hs _ _)
    hζ (I.control_discrepancy H.contains ht hs) _
  have hf' : AllowedLower k M.t M.s I.matrix.x I.u I.w f :=
    tail_allowed P M.ts I.matrix.x I.u I.w n (I.head_discrepancy M.ts)
  refine ⟨I, g+f, ?_,hg'.add hf, ?_⟩
  · rw [eval_add,hg,show f = _ from rfl,eval_mul,eval_mul,eval_C,eval_pow,Input.w,
      head_path,head_tail]
    exact he
  · intro l S h₁ h₂ h₃ h₄ h₅
    rw [eval_add]
    exact S.add_mem (hg'' l S h₁ h₂ h₃ h₄ h₅) (hf' l S h₁ h₂ h₃ h₄ h₅)

end KorasRussell.Stable
