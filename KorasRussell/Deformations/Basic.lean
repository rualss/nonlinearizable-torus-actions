module

public import KorasRussell.Basic.Regular
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Tactic.LinearCombination

/-!
# Perturbed first-kind hypersurfaces

The three variables of Q occur in the order x,z,t. The ambient
coordinates are x,y,z,t. The condition on the perturbations lives
in the Jacobian algebra of the cusp, with its two variables z,t.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Deformations
open MvPolynomial

abbrev Ambient (k : Type*) [CommRing k] := MvPolynomial (Fin 4) k
abbrev Trio (k : Type*) [CommRing k] := MvPolynomial (Fin 3) k
abbrev Plane (k : Type*) [CommRing k] := MvPolynomial (Fin 2) k

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

def at3 (Q : Trio k) (x z t : R) : R := aeval ![x,z,t] Q

theorem map_at3 (f : R →ₐ[k] S) (Q : Trio k) (x z t : R) :
    f (at3 Q x z t) = at3 Q (f x) (f z) (f t) := by
  have he : f.comp (aeval ![x,z,t]) = aeval ![f x,f z,f t] := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    fin_cases i <;> rfl
  exact DFunLike.congr_fun he Q

def originValue (Q : Trio k) : k := at3 Q 0 0 0

def jacobian (k : Type*) [CommRing k] (p q : ℕ) : Ideal (Plane k) :=
  Ideal.span {X 0^(p-1), X 1^(q-1)}

def matchAt (p q : ℕ) (Q P : Trio k) (c : k) : Prop :=
  at3 P 0 (C c ^ q * X 0) (C c ^ p * X 1) - C c ^ (p*q) * at3 Q 0 (X 0) (X 1)
    ∈ jacobian k p q

def form (p q d : ℕ) (Q : Trio k) (x y z t : R) :=
  z^p + t^q + x * at3 Q x z t + x^d * y

theorem map_form (f : R →ₐ[k] S) (p q d : ℕ) (Q : Trio k) (x y z t : R) :
    f (form p q d Q x y z t) = form p q d Q (f x) (f y) (f z) (f t) := by
  simp only [form,map_add,map_mul,map_pow,map_at3]

variable (p q d : ℕ) (Q : Trio k)

def equation : Ambient k := form p q d Q (X 0) (X 1) (X 2) (X 3)

theorem equation_map (f : Ambient k →ₐ[k] R) : f (equation p q d Q) =
    form p q d Q (f (X 0)) (f (X 1)) (f (X 2)) (f (X 3)) := map_form _ _ _ _ _ _ _ _ _

abbrev Base := Ambient k ⧸ Ideal.span {equation p q d Q}

def proj : Ambient k →ₐ[k] Base p q d Q := Ideal.Quotient.mkₐ k _

def x := proj p q d Q (X 0)
def y := proj p q d Q (X 1)
def z := proj p q d Q (X 2)
def t := proj p q d Q (X 3)

theorem relation : form p q d Q (x p q d Q) (y p q d Q) (z p q d Q) (t p q d Q) = 0 := by
  rw [x,y,z,t,← equation_map]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

def lift (a b c s : R) (h : form p q d Q a b c s = 0) : Base p q d Q →ₐ[k] R :=
  Ideal.Quotient.liftₐ _ (aeval ![a,b,c,s]) (by
    intro f hf
    obtain ⟨g,rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul,equation_map]
    simp only [aeval_X]
    exact mul_eq_zero_of_left h _)

variable (a b c s : R) (h : form p q d Q a b c s = 0)

@[simp] theorem lift_x : lift p q d Q a b c s h (x p q d Q) = a :=
  aeval_X ![a,b,c,s] (0 : Fin 4)
@[simp] theorem lift_y : lift p q d Q a b c s h (y p q d Q) = b :=
  aeval_X ![a,b,c,s] (1 : Fin 4)
@[simp] theorem lift_z : lift p q d Q a b c s h (z p q d Q) = c :=
  aeval_X ![a,b,c,s] (2 : Fin 4)
@[simp] theorem lift_t : lift p q d Q a b c s h (t p q d Q) = s :=
  aeval_X ![a,b,c,s] (3 : Fin 4)

theorem lift_proj (f : Ambient k) :
    lift p q d Q a b c s h (proj p q d Q f) = aeval ![a,b,c,s] f := rfl

theorem regular [IsDomain k] (hq : 0 < q) (hd : 0 < d) : IsRegular (x p q d Q) := by
  apply regular_mod_equation prime_X
  rintro ⟨u,hu⟩
  have he := congrArg (aeval (![0,0,1,0] : Fin 4 → k)) hu
  rw [equation_map] at he
  simp [form,zero_pow hq.ne',zero_pow hd.ne'] at he

theorem hom_ext {f g : Base p q d Q →ₐ[k] R} (hx : f (x p q d Q) = g (x p q d Q))
    (hy : f (y p q d Q) = g (y p q d Q)) (hz : f (z p q d Q) = g (z p q d Q))
    (ht : f (t p q d Q) = g (t p q d Q)) : f = g := by
  apply Ideal.Quotient.algHom_ext k
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact ht

end KorasRussell.Deformations
