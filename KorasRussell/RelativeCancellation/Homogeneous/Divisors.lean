module

public import Mathlib.RingTheory.Localization.FractionRing
public import KorasRussell.RelativeCancellation.Homogeneous.Coprime

/-!
# Reduced divisors and tests over fields

Squarefreeness suffices for descent from points with values in extension
fields. A test may omit the zeros of a relatively prime element.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

universe u

variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]

theorem squarefree_derivative (D : Derivation k B B) (p : B)
    (h : IsRelPrime p (D p)) : Squarefree p := by
  intro a ha
  apply h (dvd_of_mul_right_dvd ha)
  obtain ⟨b, hb⟩ := ha
  rw [hb, D.leibniz, D.leibniz a a, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    (dvd_mul_of_dvd_right (dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)) _)

theorem squarefree_C {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Squarefree p)
    (σ : Type*) : Squarefree (C (σ := σ) p) := by
  intro a ha
  obtain ⟨b, hb⟩ := ha
  have hn : a*a*b ≠ 0 := by rw [← hb]; exact (map_ne_zero_iff _ (C_injective _ _)).mpr hp.ne_zero
  have haa := left_ne_zero_of_mul hn
  have ha₀ := left_ne_zero_of_mul haa
  have hdeg := congrArg totalDegree hb
  rw [totalDegree_C, totalDegree_mul_of_isDomain haa (right_ne_zero_of_mul hn),
    totalDegree_mul_of_isDomain ha₀ ha₀] at hdeg
  obtain ⟨c,rfl⟩ : ∃ c, a = C c :=
    ⟨_, totalDegree_eq_zero_iff_eq_C.mp (by omega)⟩
  have h := congrArg (eval (0 : σ → R)) hb
  rw [eval_C, map_mul, map_mul, eval_C] at h
  exact (hp c ⟨_, h⟩).map C

theorem dvd_squarefree [IsDomain B] [UniqueFactorizationMonoid B] {p q : B}
    (hp : Squarefree p) (h : ∀ a : B, Prime a → a ∣ p → a ∣ q) : p ∣ q := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hp.ne_zero rfl).elim
  | h₂ p hu => exact hu.dvd
  | h₃ b a _ ha ih =>
    obtain ⟨hc, _, hb⟩ := squarefree_mul_iff.mp hp
    exact hc.mul_dvd (h _ ha (dvd_mul_right _ _))
      (ih hb (fun t ht hd => h t ht (dvd_mul_of_dvd_right hd _)))

theorem dvd_by_points [IsDomain B] [UniqueFactorizationMonoid B] (k : Type u)
    [Field k] [Algebra k B] {p r q : B} (hp : Squarefree p) (hr : IsRelPrime p r)
    (h : ∀ (K : Type u) [Field K] [Algebra k K] (φ : B →ₐ[k] K), φ p = 0 →
      φ r ≠ 0 → φ q = 0) : p ∣ q := by
  apply dvd_squarefree hp
  intro a ha ha'
  let I := Ideal.span {a}
  have : I.IsPrime := (Ideal.span_singleton_prime ha.ne_zero).mpr ha
  let K := FractionRing (B ⧸ I)
  let φ : B →ₐ[k] K := (IsScalarTower.toAlgHom k (B ⧸ I) K).comp (Ideal.Quotient.mkₐ k I)
  have he (b : B) : φ b = 0 ↔ a ∣ b := by
    change algebraMap (B ⧸ I) K (Ideal.Quotient.mk I b) = 0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
  exact (he _).mp (h K φ ((he _).mpr ha') (fun hh => ha.not_isUnit (hr ha' ((he _).mp hh))))

section Marks

variable (k : Type*) [Field k] (n m r : ℕ)

theorem U_squarefree : Squarefree (U k n m) := by
  apply squarefree_C
  apply squarefree_derivative (pderiv 2)
  simpa [Model.u, Model.first, smul_eq_mul] using x_relPrime k m

theorem V_squarefree [CharZero k] (hm : 0 < m) (hr : 0 < r) : Squarefree (V k n m r) := by
  let x : Model.Three k := X 0
  let y : Model.Three k := X 1
  let u := Model.u k m
  let s := mid r x y u
  let v := Model.v m (Polynomial.X : Polynomial k) (X 0 ^ (r-1))
  let D : Derivation k (Model.Three k) (Model.Three k) :=
    mkDerivation k ![0,x,(m : Model.Three k)*y^(m-1)]
  have hx : D x = 0 := mkDerivation_X _ _ _
  have hy : D y = x := mkDerivation_X _ _ _
  have hz : D (X 2) = m*y^(m-1) := mkDerivation_X _ _ _
  have hu : D u = 0 := by
    change D (x * X 2 - y^m) = 0
    rw [map_sub, D.leibniz, D.leibniz_pow, hx, hy, hz, smul_zero, add_zero,
      smul_eq_mul, smul_eq_mul, nsmul_eq_mul]
    ring
  have hs : D s = u*x := by
    change D (x^r+u*y) = _
    simp [hx, hy, hu, smul_eq_mul]
  have he : x*v = s^m + u*u^m := by
    have hh := Model.polynomialPair m (Polynomial.X : Polynomial k) (X 0 ^ (r-1))
    have hx' : x*x^(r-1) = x^r := by rw [← pow_succ', Nat.sub_add_cancel hr]
    change x*v = Model.middle Polynomial.X (X 0 ^ (r-1)) x y u ^ m + u * Polynomial.aeval u Polynomial.X ^ m at hh
    simp only [Model.middle, map_pow, aeval_X, Matrix.cons_val_zero, Polynomial.aeval_X,
      hx'] at hh
    exact hh
  have hv : D v = m * s^(m-1) * u := by
    have hh := congrArg D he
    simp only [map_add, D.leibniz, D.leibniz_pow, hx, hu, hs,
      smul_eq_mul, nsmul_eq_mul] at hh
    apply mul_left_cancel₀ (show x ≠ 0 from X_ne_zero _)
    linear_combination hh
  have hcop := marks_relPrime hm (x_relPrime k m) (y := y) (r := r) rfl he
  have hunit : IsUnit (m : Model.Three k) := by
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne' : (m : k) ≠ 0)).map (algebraMap k (Model.Three k))
  apply squarefree_C
  apply squarefree_derivative D
  change IsRelPrime v (D v)
  rw [hv]
  exact (hunit.isRelPrime_right.mul_right hcop.2.2.symm.pow_right).mul_right hcop.2.1.symm

end Marks
end KorasRussell.Relative.Homogeneous
