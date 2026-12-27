module

public import KorasRussell.RelativeCancellation.Homogeneous.Normalization

/-! Extract a single integral generator after clearing powers of the marked product. -/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {k A B : Type*} [CommRing k] [CommRing A] [CommRing B]
  [Algebra k A] [Algebra k B]

theorem map_generated (e : A →ₐ[k] B) {a b t x : A} (h : x ∈ generatedAway k a b t) :
    e x ∈ generatedAway k (e a) (e b) (e t) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n, ?_⟩
  rw [← map_mul, ← map_pow, ← map_mul]
  let T := enlarged k (e a) (e b) (e t)
  have he : enlarged k a b t ≤ T.comap e := by
    apply Algebra.adjoin_le
    intro x hx
    apply (T.mem_comap e _).mpr
    apply Algebra.subset_adjoin
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  exact he hn

theorem integral_generator (a b : A)
    (φ : Polynomial (Ground k) ≃ₐ[k] Localization.Away (a*b))
    (ha : φ (Polynomial.C (groundMap k (X 0))) = algebraMap A _ a)
    (hb : φ (Polynomial.C (groundMap k (X 1))) = algebraMap A _ b) :
    ∃ t : A, ∀ c : A, c ∈ generatedAway k a b t := by
  let T := Localization.Away (a*b)
  let ι := IsScalarTower.toAlgHom k A T
  obtain ⟨m,t,ht⟩ := IsLocalization.Away.surj (a*b) (φ Polynomial.X)
  let J := (enlarged k a b t).map ι
  have hf : ι (a*b) ∈ J := Subalgebra.mem_map.mpr
    ⟨_,base_le_enlarged k a b t (product_mem k a b),rfl⟩
  let W := saturation J (ι (a*b)) hf
  have hx : φ Polynomial.X ∈ W := by
    refine ⟨m, Subalgebra.mem_map.mpr ⟨t,last_mem _ _ _ _,?_⟩⟩
    rw [mul_comm (ι (a*b)^m)]
    exact ht.symm
  let π := Model.planeMap (Polynomial.X : Polynomial k)
  have hπ : φ.toAlgHom.comp π = ι.comp (aeval ![a,b]) := by
    apply MvPolynomial.algHom_ext
    intro i
    change φ (π (X i)) = ι (aeval ![a,b] (X i))
    rw [aeval_X]
    fin_cases i
    · exact ha
    · exact hb
  have hc (d : Ground k) : φ (Polynomial.C d) ∈ W := by
    let f := Model.denominator (Polynomial.X : Polynomial k)
    obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj f d
    have hh (q : Model.Plane k) : φ (Polynomial.C (groundMap k q)) = ι (aeval ![a,b] q) :=
      DFunLike.congr_fun hπ q
    have he : aeval ![a,b] f = a*b := by
      unfold f Model.denominator
      rw [Polynomial.aeval_X, map_mul, aeval_X, aeval_X]
      rfl
    refine ⟨n, Subalgebra.mem_map.mpr
      ⟨aeval ![a,b] p,base_le_enlarged k a b t (pair_mem _ _ _),?_⟩⟩
    rw [← hh, ← congrArg ι he, ← hh, ← map_pow, ← map_mul, ← map_pow, ← map_mul, mul_comm (_ ^ n)]
    exact congrArg (fun q => φ (Polynomial.C q)) hp.symm
  have hall (p : Polynomial (Ground k)) : φ p ∈ W := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact W.add_mem hf hg
    | monomial n d =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact W.mul_mem (hc d) (W.pow_mem hx n)
  refine ⟨t, fun c => ?_⟩
  have hh : ι c ∈ W := (φ.apply_symm_apply _ : φ (φ.symm (ι c)) = ι c) ▸ hall _
  obtain ⟨n,hn⟩ := hh
  obtain ⟨p,hp,he⟩ := Subalgebra.mem_map.mp hn
  rw [← map_pow, ← map_mul] at he
  obtain ⟨j,hj⟩ := IsLocalization.Away.exists_of_eq (S := T) (a*b) he
  refine ⟨j+n, ?_⟩
  rw [pow_add, mul_assoc, ← hj]
  exact (enlarged k a b t).mul_mem
    ((enlarged k a b t).pow_mem (base_le_enlarged _ _ _ _ (product_mem k a b)) _) hp

variable {n : ℕ}

def otherMap (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) : A →ₐ[k] Cylinder k n :=
  e.symm.toAlgHom.comp (IsScalarTower.toAlgHom k A (MvPolynomial (Fin n) A))

abbrev other (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) : Subalgebra k (Cylinder k n) :=
  (otherMap e).range

theorem other_eq (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) (a : A) :
    otherMap e a = e.symm (C a) := rfl

theorem other_injective (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) :
    Function.Injective (otherMap e) := e.symm.injective.comp (C_injective _ _)


theorem mark_mem (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) {p : Cylinder k n}
    {a : A} (h : e p = C a) : p ∈ other e :=
  ⟨a,(e.symm_apply_eq.mpr h.symm)⟩

theorem contains_base (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A) {u v : Cylinder k n}
    {a b : A} (hu : e u = C a) (hv : e v = C b) : base k u v ≤ other e :=
  Algebra.adjoin_le (Set.pair_subset_iff.mpr ⟨mark_mem e hu, mark_mem e hv⟩)

section Field

universe u

variable {k A : Type u} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    {n m r : ℕ} (e : Cylinder k n ≃ₐ[k] MvPolynomial (Fin n) A)

omit [CharZero k] in
theorem other_closed {p q : Cylinder k n} (hne : p*q ≠ 0) (h : p*q ∈ other e) :
    p ∈ other e ∧ q ∈ other e := by
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hne
  have : IsDomain A := Function.Injective.isDomain _ (other_injective e)
  obtain ⟨a,ha⟩ := h
  change otherMap e a = p*q at ha
  rw [other_eq, AlgEquiv.symm_apply_eq, map_mul] at ha
  have he := congrArg totalDegree ha
  rw [totalDegree_C, totalDegree_mul_of_isDomain
    ((map_ne_zero_iff _ e.injective).mpr hp) ((map_ne_zero_iff _ e.injective).mpr hq),
    eq_comm, Nat.add_eq_zero_iff] at he
  exact ⟨mark_mem e (totalDegree_eq_zero_iff_eq_C.mp he.1),
    mark_mem e (totalDegree_eq_zero_iff_eq_C.mp he.2)⟩

omit [CharZero k] in
theorem other_factor {p q : Cylinder k n} (hp : p ≠ 0) (h : p*q ∈ other e) : q ∈ other e := by
  by_cases hq : q = 0
  · rw [hq]
    exact (other e).zero_mem
  exact (other_closed e (mul_ne_zero hp hq) h).2

omit [CharZero k] in
theorem contains_saturated {u v : Cylinder k n} {a b : A}
    (hu : e u = C a) (hv : e v = C b) (hf : u*v ≠ 0) : saturatedBase k u v ≤ other e := by
  rintro p ⟨N,hn⟩
  exact other_factor e (pow_ne_zero N hf) (contains_base e hu hv hn)

theorem other_generator {a b : A}
    (hu : e (U k n m) = C a) (hv : e (V k n m r) = C b) :
    ∃ t ∈ other e, other e ≤ generatedAway k (U k n m) (V k n m r) t := by
  have hh := Model.openCancellation m (Polynomial.X : Polynomial k)
    (X 0 ^ (r-1)) Polynomial.X_ne_zero n e a b hu hv
  rw [Polynomial.aeval_X] at hh
  obtain ⟨φ,hφ₀,hφ₁⟩ := hh
  obtain ⟨t,ht⟩ := integral_generator a b φ hφ₀ hφ₁
  refine ⟨otherMap e t, ⟨t,rfl⟩, ?_⟩
  rintro p ⟨c,rfl⟩
  have h := map_generated (otherMap e) (ht c)
  rw [other_eq e a, other_eq e b, ← hu, ← hv,
    AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h
  exact h

end Field
end KorasRussell.Relative.Homogeneous
