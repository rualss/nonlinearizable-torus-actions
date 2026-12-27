module

public import KorasRussell.Cylinders.Slopes.ConeRigidity
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Five-variable presentations of the two cylinders

The index order is s,x,y,z,t. The extended projection has the single
equation of the original presentation, renamed into the last four
variables. Representatives reduced in z remain reduced after adjoining s.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open KorasRussell.Bases

namespace KorasRussell.Cylinders.Slopes

abbrev Five (k : Type*) [CommRing k] := MvPolynomial (Fin 5) k

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

def chart (π : Ambient k →ₐ[k] A) : Five k →ₐ[k] Polynomial A :=
  (Polynomial.mapAlgHom π).comp (finSuccEquiv k 4).toAlgHom

def insert (k : Type*) [Field k] : Ambient k →ₐ[k] Five k := rename Fin.succ

theorem insert_eq (f : Ambient k) : finSuccEquiv k 4 (insert k f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [insert,rename_C,finSuccEquiv_apply,eval₂Hom_C]; rfl
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,show insert k (X i) = X i.succ from rename_X _ _,
      finSuccEquiv_X_succ,map_mul]

theorem insert_degree (f : Ambient k) (i : Fin 4) :
    degreeOf i.succ (insert k f) = degreeOf i f :=
  degreeOf_rename_of_injective (Fin.succ_injective _) _

theorem chart_insert (π : Ambient k →ₐ[k] A) (f : Ambient k) :
    chart π (insert k f) = Polynomial.C (π f) := by
  rw [chart,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,insert_eq,Polynomial.coe_mapAlgHom,
    Polynomial.map_C]
  rfl

theorem chart_s (π : Ambient k →ₐ[k] A) : chart π (X 0) = Polynomial.X := by
  rw [chart,AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,finSuccEquiv_X_zero,Polynomial.coe_mapAlgHom,
    Polynomial.map_X]

theorem chart_succ (π : Ambient k →ₐ[k] A) (i : Fin 4) :
    chart π (X i.succ) = Polynomial.C (π (X i)) := by
  rw [← chart_insert]
  exact congrArg (chart π) (rename_X Fin.succ i).symm

variable {π : Ambient k →ₐ[k] A} {F : Ambient k}

theorem chart_surj (hπ : Function.Surjective π) : Function.Surjective (chart π) :=
  (Polynomial.map_surjective π.toRingHom hπ).comp (finSuccEquiv k 4).surjective

theorem chart_kernel (h : ∀ f, π f = 0 ↔ F ∣ f) (g : Five k) :
    chart π g = 0 ↔ insert k F ∣ g := by
  have he : RingHom.ker π.toRingHom = Ideal.span {F} := by
    ext f
    rw [RingHom.mem_ker,Ideal.mem_span_singleton]
    exact h f
  change finSuccEquiv k 4 g ∈ RingHom.ker (Polynomial.mapRingHom π.toRingHom) ↔ _
  rw [Polynomial.ker_mapRingHom,he,Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton,
    ← insert_eq]
  exact ⟨fun hd => by simpa using map_dvd (finSuccEquiv k 4).symm hd,
    fun hd => map_dvd (finSuccEquiv k 4) hd⟩

theorem chart_reduced {p : ℕ} (h : ∀ a, ∃ f, degreeOf 2 f < p ∧ π f = a)
    (a : Polynomial A) : ∃ f, degreeOf (3 : Fin 5) f < p ∧ chart π f = a := by
  induction a using Polynomial.induction_on with
  | C c =>
    obtain ⟨f,hf,rfl⟩ := h c
    exact ⟨insert k f, (insert_degree f 2).trans_lt hf, chart_insert _ _⟩
  | add f g hf hg =>
    obtain ⟨u,hu,rfl⟩ := hf
    obtain ⟨v,hv,rfl⟩ := hg
    exact ⟨u+v,(degreeOf_add_le _ _ _).trans_lt (max_lt hu hv),map_add _ _ _⟩
  | monomial n c ih =>
    obtain ⟨f,hf,he⟩ := ih
    refine ⟨f*X 0, (degreeOf_mul_le _ _ _).trans_lt ?_, ?_⟩
    · rwa [degreeOf_X_of_ne (by decide : (3 : Fin 5) ≠ 0),add_zero]
    · rw [map_mul,he,chart_s,pow_succ,mul_assoc]

theorem chart_nonzero {p q d : ℕ} (hp : 0 < p) {f : Five k} (hn : f ≠ 0)
    (hf : degreeOf 3 f < p) : chart (coneProj k p q d) f ≠ 0 := by
  intro hz
  obtain ⟨g,he⟩ := (chart_kernel (fun _ => cone_zero) f).mp hz
  have hne := mul_ne_zero_iff.mp (he ▸ hn :
    insert k (coneEquation k p q d)*g ≠ 0)
  rw [he,degreeOf_mul_eq hne.1 hne.2,
    show degreeOf 3 (insert k (coneEquation k p q d)) = p from
      (insert_degree _ 2).trans (cone_degree_z hp)] at hf
  omega

end KorasRussell.Cylinders.Slopes
