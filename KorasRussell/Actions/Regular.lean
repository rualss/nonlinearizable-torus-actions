module

public import KorasRussell.Actions.Basic

/-!
# Regularity and the dimension of a free orbit

We evaluate at the universal torus point and use the equalizer and
parameter-field results of the Torus library to identify the orbit field.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions

open Torus MvPolynomial
open scoped TensorProduct

variable {n m : ℕ} {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]

namespace Universal

abbrev P (n m : ℕ) := MvPolynomial (Symbols n m) ℂ
def var (n : ℕ) (i : Option (Fin m)) : P n m := X (.inl (.inl i))
def invVar (n : ℕ) (i : Option (Fin m)) : P n m := X (.inl (.inr i))

def rel (n m : ℕ) : Ideal (P n m) :=
  Ideal.span (Set.range fun i : Option (Fin m) => var n i * invVar n i - 1)
abbrev U (n m : ℕ) := P n m ⧸ rel n m
abbrev proj (n m : ℕ) := Ideal.Quotient.mkₐ ℂ (rel n m)

def unit (i : Option (Fin m)) : (U n m)ˣ := by
  let a := proj n m (X (.inl (.inl i)))
  let b := proj n m (X (.inl (.inr i)))
  have he : a*b = 1 := by
    unfold a b
    rw [← map_mul,← sub_eq_zero,← map_one (proj n m),← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  exact ⟨a,b,he,(mul_comm _ _).trans he⟩

def group (n m : ℕ) : GroupT m (U n m) := (unit none,fun i => unit (some i))
def point (n m : ℕ) : Space n (U n m) := fun i => proj n m (X (.inr i))

def subst (g : GroupT m R) (p : Space n R) : U n m →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ (rel n m) (aeval (arguments g p)) (by
    change rel n m ≤ RingHom.ker (aeval (arguments g p)).toRingHom
    rw [rel,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change aeval (arguments g p) (var n i * invVar n i - 1) = 0
    simp [var,invVar,arguments])

theorem subst_group (g : GroupT m R) (p : Space n R) :
    groupMap (subst g p) (group n m) = g := by
  exact Prod.ext (Units.ext (aeval_X (arguments g p) (.inl (.inl none))))
    (funext fun i => Units.ext (aeval_X (arguments g p) (.inl (.inl (some i)))))

theorem subst_point (g : GroupT m R) (p : Space n R) :
    subst g p ∘ point n m = p := funext fun i => aeval_X (arguments g p) (.inr i)

end Universal

theorem scalar_polynomial (f : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Space n R → R)
    (h : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
      (g : R →ₐ[ℂ] S) (p : Space n R), g (f p) = f (g ∘ p)) :
    ∃ F : MvPolynomial (Fin n) ℂ, ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (p : Space n R), aeval p F = f p := by
  refine ⟨f X, ?_⟩
  intro R _ _ p
  rw [h, show aeval p ∘ (X : Fin n → MvPolynomial (Fin n) ℂ) = p from funext (aeval_X p)]

namespace Action

open Universal in
theorem regular (A : Action n m) : A.Regular := by
  let v := A.act (group n m) (point n m)
  choose F hF using fun i => Ideal.Quotient.mkₐ_surjective ℂ (rel n m) (v i)
  refine ⟨F,?_⟩
  intro R _ _ g p
  have H := A.natural (subst g p) (group n m) (point n m)
  rw [subst_group, subst_point] at H
  rw [← H]
  funext i
  change subst g p (v i) = _
  rw [← hF i]
  rfl

theorem orbit_eq_top (A : Action n m) (p : Space n ℂ)
    (h : ∀ {R : Type} [CommRing R] [Algebra ℂ R],
      Function.Injective (fun g => A.act g (algebraMap ℂ R ∘ p))) :
    A.orbitField p = ⊤ := by
  let K := Torus.Action.K m
  let L := A.orbitField p
  let T := K ⊗[L] K
  let f : K →ₐ[ℂ] T := Algebra.TensorProduct.includeLeft
  let g : K →ₐ[ℂ] T := (Algebra.TensorProduct.includeRight (R := L)).restrictScalars ℂ
  have agree (x : K) (hx : x ∈ L) : f x = g x :=
    Algebra.TensorProduct.tmul_one_eq_one_tmul (A := K) (B := K) (⟨x,hx⟩ : L)
  let v := A.act (Torus.Action.generic m) (algebraMap ℂ K ∘ p)
  have he : f ∘ v = g ∘ v :=
    funext fun i => agree _ (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))
  have base (i : K →ₐ[ℂ] T) : i ∘ (algebraMap ℂ K ∘ p) = algebraMap ℂ T ∘ p :=
    funext fun j => i.commutes _
  unfold v at he
  rw [A.natural,A.natural,base,base] at he
  have hg := h he
  apply Torus.Action.parameter_field
  intro i
  apply Torus.Action.equalizer
  cases i with
  | none => exact congrArg (fun q => (q.1 : T)) hg
  | some i => exact congrArg (fun q => (q.2 i : T)) hg

theorem GenericallyFree.complexity {A : Action n m} (h : A.GenericallyFree) (hn : m+3=n) :
    A.ComplexityTwo := by
  obtain ⟨F,ho,h⟩ := h
  refine ⟨F,ho,?_⟩
  intro p hp
  have he : A.orbitField p = ⊤ := by
    apply orbit_eq_top
    intro R _ _
    apply h
    have hc : aeval (algebraMap ℂ R ∘ p) F = algebraMap ℂ R (aeval p F) := by
      have hh : (Algebra.ofId ℂ R).comp (aeval p) = aeval (algebraMap ℂ R ∘ p) :=
        MvPolynomial.algHom_ext fun i => by rw [AlgHom.comp_apply,aeval_X,aeval_X]; rfl
      exact (DFunLike.congr_fun hh F).symm
    rw [hc]
    exact (isUnit_iff_ne_zero.mpr hp).map _
  rw [he,IntermediateField.topEquiv.trdeg_eq,Torus.Action.degree]
  refine ⟨rfl,?_⟩
  simp only [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_fintype,Fintype.card_fin,
    Cardinal.lift_id]
  norm_cast

end Action
end KorasRussell.Actions
