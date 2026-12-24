module

public import Torus.Action
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Polynomial witnesses for regularity

Extract coordinate polynomials from the universal point. For a torus
parameter we use two symbols, for the parameter and its inverse.
-/

@[expose] public section
noncomputable section
namespace Torus.Regular
open MvPolynomial

variable {d : ℕ} {R : Type} [CommRing R] [Algebra ℂ R]
abbrev Index (d : ℕ) := Fin 4 ⊕ Fin d
abbrev Param (d : ℕ) := Option (Fin d)
abbrev Vars (d : ℕ) := (Param d ⊕ Param d) ⊕ Index d
abbrev P (d : ℕ) := MvPolynomial (Vars d) ℂ

def var (i : Param d) : P d := X (.inl (.inl i))
def invVar (i : Param d) : P d := X (.inl (.inr i))

def rel (d : ℕ) : Ideal (P d) := Ideal.span (Set.range fun i => var i * invVar i - 1)
abbrev U (d : ℕ) := P d ⧸ rel d
abbrev proj (d : ℕ) : P d →ₐ[ℂ] U d := Ideal.Quotient.mkₐ _ _

theorem unit_eq (i : Param d) : proj d (var i) * proj d (invVar i) = 1 := by
  rw [← map_mul,← sub_eq_zero,← map_one (proj d),← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)

def unit (i : Param d) : (U d)ˣ :=
  ⟨proj d (var i),proj d (invVar i),unit_eq i,by rw [mul_comm,unit_eq]⟩
def tg (d : ℕ) : GroupT d (U d) := (unit none,fun i => unit (some i))
def pt (d : ℕ) : Aff d (U d) :=
  (fun i => proj d (X (.inr (.inl i))), fun i => proj d (X (.inr (.inr i))))

def coords (g : GroupT d R) (p : Aff d R) : Vars d → R :=
  let v : Param d → Rˣ := fun i => i.elim g.1 g.2
  Sum.elim (Sum.elim (fun i => ↑(v i)) (fun i => ↑(v i)⁻¹)) (Sum.elim p.1 p.2)

def subst (g : GroupT d R) (p : Aff d R) : U d →ₐ[ℂ] R :=
  Ideal.Quotient.liftₐ (rel d) (aeval (coords g p)) (by
    change rel d ≤ RingHom.ker (aeval (coords g p)).toRingHom
    rw [rel,Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    change aeval (coords g p) (var i*invVar i - 1) = 0
    simp [var,invVar,coords])

theorem specialize (g : GroupT d R) (p : Aff d R) (w : P d) :
    subst g p (proj d w) = aeval (coords g p) w := rfl

theorem group (g : GroupT d R) (p : Aff d R) : groupMap (subst g p) (tg d) = g := by
  apply Prod.ext
  · exact Units.ext (aeval_X (coords g p) (.inl (.inl none)))
  · exact funext fun i => Units.ext (aeval_X (coords g p) (.inl (.inl (some i))))

theorem point (g : GroupT d R) (p : Aff d R) : affMap (subst g p) (pt d) = p :=
  Prod.ext (funext fun i => aeval_X (coords g p) (.inr (.inl i)))
    (funext fun i => aeval_X (coords g p) (.inr (.inr i)))

theorem regular (A : Action d) :
    ∃ F : Aff d (P d), ∀ {R : Type} [CommRing R] [Algebra ℂ R]
      (g : GroupT d R) (p : Aff d R), A.act g p = affMap (aeval (coords g p)) F := by
  let v := A.act (tg d) (pt d)
  choose f hf using fun i => Ideal.Quotient.mkₐ_surjective ℂ (rel d) (v.1 i)
  choose h hh using fun i => Ideal.Quotient.mkₐ_surjective ℂ (rel d) (v.2 i)
  have he : v = affMap (proj d) (f,h) :=
    Prod.ext (funext fun i => (hf i).symm) (funext fun i => (hh i).symm)
  refine ⟨(f,h),?_⟩
  intro R _ _ g p
  have H := A.natural (subst g p) (tg d) (pt d)
  dsimp only [v] at he
  rw [group,point,he] at H
  exact H.symm

def PolynomialMap (F : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Aff d R → Aff d R) :=
  ∃ q : Aff d (MvPolynomial (Index d) ℂ), ∀ {R : Type} [CommRing R] [Algebra ℂ R]
    (p : Aff d R), F p = affMap (aeval (Sum.elim p.1 p.2)) q

theorem polynomial_map (F : ∀ {R : Type} [CommRing R] [Algebra ℂ R], Aff d R → Aff d R)
    (h : ∀ {R S : Type} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
      (f : R →ₐ[ℂ] S) (p : Aff d R), affMap f (F p) = F (affMap f p)) :
    PolynomialMap (@F) := by
  let p : Aff d (MvPolynomial (Index d) ℂ) := (fun i => X (.inl i),fun i => X (.inr i))
  refine ⟨F p,?_⟩
  intro R _ _ v
  rw [h]
  exact congrArg F (Prod.ext (funext fun i => (aeval_X (Sum.elim v.1 v.2) (.inl i)).symm)
    (funext fun i => (aeval_X (Sum.elim v.1 v.2) (.inr i)).symm))

theorem change (J : Change d) :
    PolynomialMap (fun {_} _ _ => J.app) ∧ PolynomialMap (fun {_} _ _ => J.app.symm) := by
  refine ⟨polynomial_map _ J.natural,polynomial_map _ ?_⟩
  intro R S _ _ _ _ f p
  apply J.app.injective
  simp only [← J.natural,Equiv.apply_symm_apply]

end Torus.Regular
