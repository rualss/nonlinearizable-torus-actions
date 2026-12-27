module

public import KorasRussell.Actions.Cyclic

/-!
# Disconnected fixed loci exclude linearization

Two fixed points can be joined in linear coordinates by an affine
line of fixed points. Pulling back a separating idempotent along
this line gives a nonconstant idempotent in a polynomial domain.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Actions.Action
open Torus MvPolynomial

variable {n m r : ℕ} {A : Action n m}

theorem DisconnectedCyclic.not_linearizable (h : A.DisconnectedCyclic r) :
    ¬ A.Linearizable := by
  obtain ⟨g,F,-,hs,⟨p,hp,hp'⟩,q,hq,hq'⟩ := h
  rintro ⟨J,hJ⟩
  obtain ⟨L,hL⟩ := hJ g
  let line : Space n (Polynomial ℂ) := fun i =>
    (1-Polynomial.X)*Polynomial.C (J.app p i) + Polynomial.X*Polynomial.C (J.app q i)
  let v (t : ℂ) := (1-t) • J.app p + t • J.app q
  have he (t : ℂ) : Polynomial.aeval (R := ℂ) t ∘ line = v t := by
    funext i
    simp [v,line]
    exact mul_comm _ _
  have hv (t : ℂ) : A.act g (J.app.symm (v t)) = J.app.symm (v t) := by
    apply J.app.injective
    rw [hL, Equiv.apply_symm_apply]
    rw [show v t = _ from rfl, map_add, map_smul, map_smul, ← hL, ← hL, hp, hq]
  let P := aeval (J.app.symm line) F
  have ev (t : ℂ) : Polynomial.eval t P = aeval (J.app.symm (v t)) F := by
    change ((Polynomial.aeval t).comp (aeval (J.app.symm line))) F = _
    rw [MvPolynomial.comp_aeval]
    change aeval (Polynomial.aeval (R := ℂ) t ∘ J.app.symm line) F = _
    rw [J.inv_natural, he]
  have hi : P^2=P := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_pow, ev]
    exact hs _ (by change A.act (constant ℂ g) _ = _; rw [constant_self]; exact hv t)
  rcases eq_zero_or_one_of_sq_eq_self hi with h₀ | h₁
  · have hh := ev 1
    simp [v,h₀,hq'] at hh
  · have hh := ev 0
    simp [v,h₁,hp'] at hh

end KorasRussell.Actions.Action
