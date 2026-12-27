module

public import KorasRussell.Actions.Cyclic

/-!
# Image conjugacy and base change

Effectiveness recovers the group isomorphism from a conjugacy of
the images. For each fixed pair of group elements a polynomial identity
over the complex points holds over every test algebra. The induced
group map need not be assumed algebraic.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions.Action
open Torus MvPolynomial

variable {n m : ℕ} {A B : Action n m}

theorem Conjugate.symm (h : A.Conjugate B) : B.Conjugate A := by
  obtain ⟨J,α,hJ⟩ := h
  refine ⟨J.symm,α.symm,fun g p => ?_⟩
  change J.app.symm _ = A.act (α.symm g) (J.app.symm p)
  rw [Equiv.symm_apply_eq,hJ, α.apply_symm_apply,Equiv.apply_symm_apply]

theorem Conjugate.images (h : A.Conjugate B) : A.ImagesConjugate B := by
  obtain ⟨J,α,hJ⟩ := h
  refine ⟨J,fun g => ⟨α g,hJ g⟩,?_⟩
  intro b
  obtain ⟨a,rfl⟩ := α.surjective b
  exact ⟨a,hJ a⟩

theorem Effective.faithful (h : A.Effective) {g b : GroupT m ℂ}
    (he : ∀ p : Space n ℂ, A.act g p = A.act b p) : g = b := by
  have hh : b⁻¹*g=1 := h _ fun p => by
    rw [A.mult,he,← A.mult,inv_mul_cancel,A.identity]
  exact (inv_mul_eq_one.mp hh).symm

theorem ImagesConjugate.conjugate (h : A.ImagesConjugate B) (ha : A.Effective)
    (hb : B.Effective) : A.Conjugate B := by
  obtain ⟨J,f,hf⟩ := h
  choose α hα using f
  have he {g b : GroupT m ℂ}
      (hk : ∀ p : Space n ℂ, J.app (A.act g p) = B.act b (J.app p)) : α g = b := by
    apply hb.faithful
    intro p
    obtain ⟨x,rfl⟩ := J.app.surjective p
    exact (hα g x).symm.trans (hk x)
  have hi : Function.Injective α := by
    intro g b hh
    apply ha.faithful
    intro p
    apply J.app.injective
    rw [hα,hα,hh]
  have hs : Function.Surjective α := by
    intro b
    obtain ⟨g,hg⟩ := hf b
    exact ⟨g,he hg⟩
  have hm (g b : GroupT m ℂ) : α (g*b) = α g * α b :=
    he (fun p => by rw [A.mult,hα,hα,B.mult])
  exact ⟨⟨J.app,J.natural⟩,⟨Equiv.ofBijective α ⟨hi,hs⟩,hm⟩,hα⟩

theorem extend_equivariance (J : Change n) (g b : GroupT m ℂ)
    (h : ∀ p : Space n ℂ, J.app (A.act g p) = B.act b (J.app p))
    {R : Type} [CommRing R] [Algebra ℂ R] (p : Space n R) :
    J.app (A.act (constant R g) p) = B.act (constant R b) (J.app p) := by
  let P := MvPolynomial (Fin n) ℂ
  let u := J.app (A.act (constant P g) X)
  let v := B.act (constant P b) (J.app X)
  have base {S : Type} [CommRing S] [Algebra ℂ S] (w : Space n S) :
      aeval w ∘ u = J.app (A.act (constant S g) w) ∧
      aeval w ∘ v = B.act (constant S b) (J.app w) := by
    have hw : aeval (R := ℂ) w ∘ X = w := funext (aeval_X w)
    rw [show u = _ from rfl,show v = _ from rfl,J.natural,A.natural,B.natural,J.natural,
      map_constant,map_constant,hw]
    exact ⟨rfl,rfl⟩
  have huv : u = v := by
    funext i
    apply MvPolynomial.funext
    intro w
    have H := base w
    rw [constant_self,constant_self,h] at H
    exact congrFun (H.1.trans H.2.symm) i
  exact (base p).1.symm.trans (by rw [huv,(base p).2])

end KorasRussell.Actions.Action
