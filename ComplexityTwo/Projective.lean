module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Tactic.LinearCombination

/-!
Projectivity certificate for §12. This avoids checking every localization.
Two linear maps split the inclusion into the sum of two free modules. Their
construction uses the determinant form of Nakayama's lemma twice.
-/
@[expose] public section

namespace ComplexityTwo.Projective
noncomputable section
open scoped Pointwise

variable {A M N P : Type*} [CommRing A]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup P] [Module A P]

/-- Pull a linear map back along an injective linear map. -/
theorem pullback (f : M →ₗ[A] N) (g : P →ₗ[A] N) (hf : Function.Injective f)
    (hg : ∀ p, g p ∈ f.range) : ∃ h : P →ₗ[A] M, ∀ p, f (h p) = g p := by
  choose h hh using (fun p => LinearMap.mem_range.mp (hg p))
  let H : P →ₗ[A] M := {
    toFun := h
    map_add' := by intro a b; apply hf; rw [map_add,hh,hh,hh,map_add]
    map_smul' := by
      intro c a
      change h (c • a) = c • h a
      apply hf
      rw [map_smul,hh,hh,map_smul] }
  exact ⟨H,hh⟩

abbrev Residue (x : A) := A ⧸ Ideal.span {x}

variable (x : A) (n : ℕ)

def reduce : (Fin n → A) →ₗ[A] (Fin n → Residue x) where
  toFun v i := Ideal.Quotient.mk _ (v i)
  map_add' := by intro v w; ext i; simp
  map_smul' := by
    intro r v
    ext i
    change Ideal.Quotient.mk _ (r * v i) = r • Ideal.Quotient.mk (Ideal.span {x}) (v i)
    rw [map_mul,Algebra.smul_def]; rfl

theorem reduce_surj : Function.Surjective (reduce x n) := by
  intro u
  choose v hv using (fun i => Ideal.Quotient.mk_surjective (u i))
  exact ⟨v,funext hv⟩

theorem reduce_zero (v : Fin n → A) (h : reduce x n v = 0) : ∃ w, v=x • w := by
  have hw (i) : x ∣ v i :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun h i))
  choose w hw' using hw
  exact ⟨w,funext hw'⟩

variable {n x} [IsNoetherianRing A] [IsDomain A]

theorem lift_inj (M : Submodule A (Fin n → A)) (q : M →ₗ[A] (Fin n → Residue x))
    (D : (Fin n → A) →ₗ[A] M) (hD : q.comp D = reduce x n)
    (hx : x ≠ 0) (hn : ¬ IsUnit x) : Function.Injective D := by
  have hk : D.ker ≤ Ideal.span {x} • D.ker := by
    intro v hv
    have hr : reduce x n v = 0 := by
      rw [← hD,LinearMap.comp_apply,LinearMap.mem_ker.mp hv,map_zero]
    obtain ⟨w,rfl⟩ := reduce_zero x n v hr
    rw [Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨w, LinearMap.mem_ker.mpr ?_, rfl⟩
    rw [LinearMap.mem_ker,map_smul] at hv
    apply Subtype.ext
    funext j
    have hh := congrArg (fun u : M => u.val j) hv
    change x * (D w).val j = 0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hx
  obtain ⟨r, hr, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ (IsNoetherian.noetherian _) hk
  have hne : r ≠ 0 := by
    intro he
    rw [he,zero_sub,Ideal.mem_span_singleton] at hr
    exact hn (isUnit_iff_dvd_one.mpr (dvd_neg.mp hr))
  rw [injective_iff_map_eq_zero]
  intro v hv
  funext j
  have hh : r*v j=0 := congrFun (hkill v (LinearMap.mem_ker.mpr hv)) j
  exact (mul_eq_zero.mp hh).resolve_left hne

/-- A certificate of projectivity as a direct summand of A^(2n).
M may be any submodule satisfying the two stated properties. -/
theorem certificate (M : Submodule A (Fin n → A)) (q : M →ₗ[A] (Fin n → Residue x))
    (hq : Function.Surjective q) (hk : q.ker = Ideal.span {x} • ⊤)
    (hx : x ≠ 0) (hn : ¬ IsUnit x) (m : ℕ)
    (hlow : ∀ v : Fin n → A, x^m • v ∈ M) :
    ∃ (s : M →ₗ[A] ((Fin n → A) × (Fin n → A)))
      (t : ((Fin n → A) × (Fin n → A)) →ₗ[A] M), t.comp s = LinearMap.id := by
  obtain ⟨D,hD⟩ := Module.projective_lifting_property q (reduce x n) hq
  have hi := lift_inj M q D hD hx hn
  have hm : (⊤ : Submodule A M) ≤ D.range ⊔ Ideal.span {x} • ⊤ := by
    intro v _
    obtain ⟨w,hw⟩ := reduce_surj x n (q v)
    rw [← hD,LinearMap.comp_apply] at hw
    rw [← hk]
    apply Submodule.mem_sup.mpr
    exact ⟨D w,⟨w,rfl⟩,v-D w,LinearMap.mem_ker.mpr (by rw [map_sub,hw,sub_self]),
      add_sub_cancel _ _⟩
  obtain ⟨g,hg,hg'⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian _) le_rfl hm
  let G : M →ₗ[A] M := g • LinearMap.id
  have hG (v : M) : G v ∈ D.range :=
    hg' ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨v,Submodule.mem_top,rfl⟩)
  obtain ⟨J,hJ⟩ := pullback D G hi hG
  let E : (Fin n → A) →ₗ[A] M :=
    LinearMap.codRestrict M (x^m • LinearMap.id) hlow
  have hE (v : M) : E (M.subtype v) = x^m • v := rfl
  have hg1 : IsCoprime x g := by
    obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hg
    rw [sub_eq_iff_eq_add'.mp ha]
    exact isCoprime_one_right.add_mul_left_right a
  obtain ⟨a,b,hab⟩ := (show IsCoprime (x^m) g from hg1.pow_left)
  refine ⟨M.subtype.prod J, (a • E).coprod (b • D), ?_⟩
  apply LinearMap.ext
  intro v
  change a • E (M.subtype v) + b • D (J v) = v
  have hGv : D (J v) = g • v := hJ v
  rw [hE,hGv,← mul_smul,← mul_smul,← add_smul, hab,one_smul]

theorem projective (M : Submodule A (Fin n → A)) (q : M →ₗ[A] (Fin n → Residue x))
    (hq : Function.Surjective q) (hk : q.ker = Ideal.span {x} • ⊤)
    (hx : x ≠ 0) (hn : ¬ IsUnit x) (m : ℕ)
    (hlow : ∀ v : Fin n → A, x^m • v ∈ M) : Module.Projective A M := by
  obtain ⟨s,t,ht⟩ := certificate M q hq hk hx hn m hlow
  exact Module.Projective.of_split s t ht

end
end ComplexityTwo.Projective
