module

public import KorasRussell.Cylinders.Slopes.Weights

/-!
# Leading parts in the polynomial cylinder

A leading part records an upper weight and a value on the initial
cone cylinder. The value is independent of the chosen representative.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Slopes

variable {k : Type*} [Field k] {p q d N M : ℕ}

abbrev source (k : Type*) [Field k] (p q d : ℕ) := Polynomial (KR k p q d)
abbrev target (k : Type*) [Field k] (p q d : ℕ) := Polynomial (Cone k p q d)

def Form (N M : ℕ) (r : Weight) (a : source k p q d) (u : target k p q d) : Prop :=
  ∃ f g, Leading (pole p q d N M) r f g ∧
    chart (KR.proj k p q d) f = a ∧ chart (coneProj k p q d) g = u

namespace Form

variable {a b : source k p q d} {u v : target k p q d} {r s : Weight}

theorem scalar (c : k) : Form N M 0 (algebraMap k (source k p q d) c)
    (algebraMap k (target k p q d) c) :=
  ⟨C c,C c,Leading.self (isWeightedHomogeneous_C _ c),
    (chart (KR.proj k p q d)).commutes _,(chart (coneProj k p q d)).commutes _⟩

theorem variable_s : Form N M 0 (Polynomial.X : source k p q d) Polynomial.X :=
  ⟨X 0,X 0,Leading.self (isWeightedHomogeneous_X _ _ _),chart_s _,chart_s _⟩

theorem generator (i : Fin 4) :
    Form N M (pole p q d N M i.succ)
      (Polynomial.C (KR.proj k p q d (X i))) (Polynomial.C (coord k p q d i)) :=
  ⟨X i.succ,X i.succ,Leading.self (isWeightedHomogeneous_X _ _ _),chart_succ _ _,chart_succ _ _⟩

theorem zero : Form N M r (0 : source k p q d) 0 :=
  ⟨0,0,Leading.zero,map_zero _,map_zero _⟩

theorem add (h : Form N M r a u) (h' : Form N M r b v) : Form N M r (a+b) (u+v) := by
  obtain ⟨f,g,hfg,rfl,rfl⟩ := h
  obtain ⟨j,l,hjl,rfl,rfl⟩ := h'
  exact ⟨_,_,hfg.add hjl,map_add _ _ _,map_add _ _ _⟩

theorem mul (h : Form N M r a u) (h' : Form N M s b v) : Form N M (r+s) (a*b) (u*v) := by
  obtain ⟨f,g,hfg,rfl,rfl⟩ := h
  obtain ⟨j,l,hjl,rfl,rfl⟩ := h'
  exact ⟨_,_,hfg.mul hjl,map_mul _ _ _,map_mul _ _ _⟩

theorem neg (h : Form N M r a u) : Form N M r (-a) (-u) := by
  have hh := (scalar (-1 : k)).mul h
  simpa only [zero_add,map_neg,map_one,neg_one_mul] using hh

theorem sub (h : Form N M r a u) (h' : Form N M r b v) : Form N M r (a-b) (u-v) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact h.add h'.neg

theorem weaken (h : Form N M r a u) (hlt : r < s) : Form N M s a 0 := by
  obtain ⟨f,g,hfg,rfl,rfl⟩ := h
  exact ⟨_,_,hfg.weaken hlt,rfl,map_zero _⟩

theorem unique (hc : M*p*q < N) (h : Form N M r a u) (h' : Form N M r a v) : u = v := by
  have hh := h.sub h'
  rw [sub_self] at hh
  obtain ⟨f,g,hfg,hf,hg⟩ := hh
  have hn : insert k (coneEquation k p q d) ≠ 0 := by
    intro h₀
    have hu := congrArg (finSuccEquiv k 4) h₀
    rw [insert_eq,map_zero,Polynomial.C_eq_zero] at hu
    exact cone_ne_zero hu
  have hd := (chart_kernel (fun _ => proj_zero) _).mp hf
  exact sub_eq_zero.mp (hg.symm.trans ((chart_kernel (fun _ => cone_zero) _).mpr
    ((leading_cylinder k d hc).dvd hn hfg hd)))

theorem exists_form (a : source k p q d) (N M : ℕ) : ∃ r u, Form N M r a u := by
  obtain ⟨f,rfl⟩ := chart_surj (π := KR.proj k p q d) (Ideal.Quotient.mkₐ_surjective _ _) a
  by_cases h : f = 0
  · rw [h,map_zero]
    exact ⟨0,0,zero⟩
  obtain ⟨r,g,hfg,_⟩ := Leading.exists_nonzero (pole p q d N M) h
  exact ⟨r,_,f,g,hfg,rfl,rfl⟩

end Form
end KorasRussell.Cylinders.Slopes
