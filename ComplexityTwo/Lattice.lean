module

public import ComplexityTwo.Gluing
public import ComplexityTwo.Projective

/-!
The matrix lattice of §12, multiplied by x^c so that it lies in A^n.
If J and J⁻¹ have poles at most c, use L=x^c J⁻¹, K=x^c J and m=2c.
These operations on vectors are taken as A-linear maps after restricting scalars.
-/
@[expose] public section

namespace ComplexityTwo.Lattice
open Gluing Projective
open scoped Pointwise
noncomputable section

variable {A : Type*} [CommRing A] (x : A) (n : ℕ)

abbrev V := Fin n → Hat x
abbrev End := V x n →ₗ[A] V x n
abbrev π := AdicCompletion.evalOneₐ (Ideal.span {x})

def extend : (Fin n → A) →ₗ[A] V x n where
  toFun v i := algebraMap A (Hat x) (v i)
  map_add' := by intro v w; ext i; simp
  map_smul' := by
    intro a v
    funext j
    change algebraMap A (Hat x) (a * v j) = a • algebraMap A (Hat x) (v j)
    rw [map_mul,Algebra.smul_def]

def residue : V x n →ₗ[A] (Fin n → Residue x) where
  toFun v i := π x (v i)
  map_add' := by intro v w; funext i; exact map_add (π x) _ _
  map_smul' := by intro a v; funext i; exact map_smul (π x) _ _

theorem residue_surj : Function.Surjective (residue x n) := by
  intro u
  choose v hv using (fun j => AdicCompletion.evalOneₐ_surjective (Ideal.span {x}) (u j))
  exact ⟨v,funext hv⟩

theorem residue_zero (v : V x n) : residue x n v = 0 ↔ ∃ w, v=x • w := by
  have he (j) : π x (v j) = 0 ↔ algebraMap A (Hat x) x ∣ v j := by
    change (π x).toRingHom (v j) = 0 ↔ _
    rw [← RingHom.mem_ker, AdicCompletion.ker_evalOneₐ_eq_map _ (Submodule.fg_span_singleton x),
      Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton]
  constructor
  · intro h
    choose w hw using (fun j => (he j).mp (congrFun h j))
    exact ⟨w,funext (fun j => (hw j).trans (Algebra.smul_def x (w j)).symm)⟩
  · rintro ⟨w,h⟩
    funext j
    apply (he j).mpr
    exact ⟨w j,by rw [h,Pi.smul_apply,Algebra.smul_def]⟩

theorem density (v : V x n) (k : ℕ) :
    ∃ (a : Fin n → A) (u : V x n), v-extend x n a=x^k • u := by
  choose a ha using (fun j => completion_density x k (v j))
  choose u hu using ha
  refine ⟨a,u,?_⟩
  funext j
  change v j-algebraMap A (Hat x) (a j)=x^k • u j
  rw [hu, Algebra.smul_def, map_pow]

variable {n x}

/-- An integral model of x^c M'. -/
def lattice (L : End x n) : Submodule A (Fin n → A) :=
  L.range.comap (extend x n)

theorem lower_bound (L K : End x n) (m : ℕ) (h : ∀ a, L (K a) = x^m • a)
    (v : Fin n → A) : x^m • v ∈ lattice L := by
  refine ⟨K (extend x n v), ?_⟩
  rw [h,map_smul]

theorem cancel_hat (hx : IsLeftRegular x)
    (m : ℕ) {u v : V x n} (h : x^m • u=x^m • v) : u=v := by
  funext i
  have hi := congrFun h i
  rw [Pi.smul_apply,Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_pow] at hi
  exact (completion_regular x hx).pow m hi

theorem inverse_lift (hx : IsLeftRegular x)
    (L K : End x n) (m : ℕ) (h : ∀ a, K (L a) = x^m • a) :
    ∃ J : lattice L →ₗ[A] V x n, ∀ v, L (J v) = extend x n v.val := by
  have hL : Function.Injective L := by
    intro a b hab
    apply cancel_hat hx m
    rw [← h, ← h, hab]
  exact pullback L ((extend x n).comp (lattice L).subtype) hL (fun v => v.property)

/-- If J(v)=0 modulo x, divide the integral vector v by x. The quotient
again belongs to the lattice, even though L need not be invertible modulo x. -/
theorem kernel (hx : IsLeftRegular x)
    (L : End x n) (J : lattice L →ₗ[A] V x n)
    (hJ : ∀ v, L (J v) = extend x n v.val) :
    ((residue x n).comp J).ker = Ideal.span {x} • ⊤ := by
  ext v
  rw [LinearMap.mem_ker,LinearMap.comp_apply,residue_zero,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨w,hw⟩
    have he : extend x n v.val = x • L w := by rw [← hJ,hw,map_smul]
    have hdiv (j) : x ∣ v.val j := by
      have hh := congrFun he j
      change algebraMap A (Hat x) (v.val j)=x • (L w) j at hh
      have href := (modPow_inj_iff _ _ 1).mp (completion_reflects x 1)
      simp only [pow_one] at href
      exact href _ ⟨_, hh.trans (Algebra.smul_def _ _)⟩
    choose a ha using hdiv
    have hva : v.val = x • a := funext ha
    have hma : a ∈ lattice L := by
      refine ⟨w,?_⟩
      apply cancel_hat hx 1
      rw [pow_one,← he,hva,map_smul]
    exact ⟨⟨a,hma⟩,Submodule.mem_top,Subtype.ext hva.symm⟩
  · rintro ⟨u,_,rfl⟩
    exact ⟨J u, map_smul J x u⟩

theorem surj (hx : IsLeftRegular x)
    (L K : End x n) (m : ℕ)
    (hLK : ∀ a, L (K a) = x^m • a) (hKL : ∀ a, K (L a) = x^m • a)
    (J : lattice L →ₗ[A] V x n) (hJ : ∀ v, L (J v) = extend x n v.val) :
    Function.Surjective ((residue x n).comp J) := by
  intro b
  obtain ⟨u,rfl⟩ := residue_surj x n b
  obtain ⟨a,w,hw⟩ := density x n (L u) (m+1)
  have he : L (u-x • K w) = extend x n a := by
    rw [map_sub,map_smul,hLK,← mul_smul,← pow_succ',← hw,sub_sub_cancel]
  let v : lattice L := ⟨a,⟨_,he⟩⟩
  have hu : J v = u-x • K w := by
    apply cancel_hat hx m
    rw [← hKL, ← hKL, hJ, he]
  refine ⟨v,?_⟩
  have hz : residue x n (x • K w) = 0 := (residue_zero x n _).mpr ⟨K w,rfl⟩
  rw [LinearMap.comp_apply,hu,map_sub,hz,sub_zero]

/-- The residue isomorphism of §12 and the finite projective module needed
for Quillen–Suslin. In addition, the module splits off A^(2n). -/
theorem lattice_certificate [IsNoetherianRing A] [IsDomain A] (hx : x ≠ 0) (hn : ¬ IsUnit x)
    (L K : End x n) (m : ℕ)
    (hLK : ∀ a, L (K a) = x^m • a) (hKL : ∀ a, K (L a) = x^m • a) :
    let M := lattice L
    M.FG ∧ Module.Projective A M ∧
    Nonempty ((M ⧸ (Ideal.span {x} • (⊤ : Submodule A M))) ≃ₗ[A] (Fin n → Residue x)) ∧
    ∃ (s : M →ₗ[A] ((Fin n → A) × (Fin n → A)))
      (t : ((Fin n → A) × (Fin n → A)) →ₗ[A] M), t.comp s = LinearMap.id := by
  intro M
  have hr := (isRegular_iff_ne_zero.mpr hx).left
  obtain ⟨J,hJ⟩ := inverse_lift hr L K m hKL
  have hker := kernel hr L J hJ
  have hsurj := surj hr L K m hLK hKL J hJ
  obtain ⟨s,t,ht⟩ := certificate M _ hsurj hker hx hn m (lower_bound L K m hLK)
  refine ⟨IsNoetherian.noetherian _, Module.Projective.of_split s t ht, ?_, s,t,ht⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans
    (LinearMap.quotKerEquivOfSurjective _ hsurj)⟩

end
end ComplexityTwo.Lattice
