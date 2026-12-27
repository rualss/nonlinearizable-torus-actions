module

public import KorasRussell.Cylinders.Separated.Resultant
public import KorasRussell.Cylinders.Linear.Clearing

/-!
# Comparing two values of a polynomial argument

For P monic of positive degree, the two copies of the free variable
are related by P(U)=P(w). The resultant against P(U)−P(w) is a
multiplicative function with values in T[P(w)].
-/

@[expose] public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated

variable {T R S : Type*} [CommRing T] [CommRing R] [CommRing S]

/-- A monic polynomial transported to coefficients in R, at the level y. -/
def relation (P : T[X]) (F : T →+* R) (y : R) : R[X] := P.map F - C y

variable {P : T[X]}

theorem relation_degree [Nontrivial R] (hm : P.Monic) (F : T →+* R) (y : R) :
    (relation P F y).natDegree = P.natDegree := by
  rw [relation, natDegree_sub_C, hm.natDegree_map]

theorem relation_monic [Nontrivial R] (hm : P.Monic) (hp : 0 < P.natDegree)
    (F : T →+* R) (y : R) : (relation P F y).Monic := by
  apply (hm.map F).sub_of_left
  apply degree_C_lt.trans_le
  rw [degree_eq_natDegree (hm.map F).ne_zero, hm.natDegree_map]
  exact_mod_cast hp

theorem map_relation (P : T[X]) (F : T →+* R) (y : R) (φ : R →+* S) :
    (relation P F y).map φ = relation P (φ.comp F) (φ y) := by
  rw [relation, Polynomial.map_sub, Polynomial.map_map, map_C, relation]

theorem eval_coeff (φ : T[X] →+* R) (G : T[X]) :
    eval (φ X) (G.map (φ.comp C)) = φ G := by
  rw [eval_map, ← eval₂_map, eval₂_at_apply, eval_map]
  exact congrArg φ (show G.comp X = G from comp_X)

/-- The norm formed before imposing any quotient relation in T[w]. -/
def normP (P G : T[X]) : T[X] := res (relation P C P) (G.map C)

/-- A polynomial expression in P with coefficients in T. -/
def InParameter (P F : T[X]) : Prop := ∃ H : T[X], H.comp P = F

theorem normP_inParameter [Nontrivial T] (hm : P.Monic) (hp : 0 < P.natDegree)
    (G : T[X]) : InParameter P (normP P G) := by
  let ψ := (aeval P : T[X] →ₐ[T] T[X]).toRingHom
  have hc : ψ.comp C = C := RingHom.ext (fun c => aeval_C P c)
  have he : ψ X = P := aeval_X P
  refine ⟨res (relation P C X) (G.map C), ?_⟩
  rw [comp_eq_aeval]
  change ψ _ = _
  rw [map_res (relation_monic hm hp C X), map_relation, map_map, he, hc, normP]

theorem normP_mul [Nontrivial T] (hm : P.Monic) (hp : 0 < P.natDegree) (G H : T[X]) :
    normP P (G*H) = normP P G * normP P H := by
  rw [normP, Polynomial.map_mul, res_mul (relation_monic hm hp C P)]
  rfl

theorem normP_C [Nontrivial T] (hm : P.Monic) (hp : 0 < P.natDegree) (t : T) :
    normP P (C t) = C t ^ P.natDegree := by
  rw [normP, map_C, res_C (relation_monic hm hp C P), relation_degree hm]

theorem dvd_normP [Nontrivial T] (hm : P.Monic) (hp : 0 < P.natDegree) (G : T[X]) :
    G ∣ normP P G := by
  have hr : eval X (relation P C P) = 0 := by rw [relation, eval_sub, eval_C,
    eval_map, show eval₂ C X P = P from comp_X, sub_self]
  have h := eval_dvd_res (show 0 < (relation P C P).natDegree by rwa [relation_degree hm])
    hr (G.map C)
  rwa [eval_map, show eval₂ C X G = G from comp_X] at h

theorem map_normP [Nontrivial T] [Nontrivial R] (hm : P.Monic) (hp : 0 < P.natDegree)
    (φ : T[X] →+* R) (G : T[X]) :
    φ (normP P G) = res (relation P (φ.comp C) (φ P)) (G.map (φ.comp C)) := by
  rw [normP, map_res (relation_monic hm hp C P), map_relation, map_map]

end KorasRussell.Cylinders.Separated
