module

public import KorasRussell.CyclicCovers.Curves.Centering

/-!
# Scalar divisors and the leading square class of a binary norm

Every factor of a polynomial over the algebraically closed ground field
comes from that field up to scale. For a primitive binary norm with
squarefree nonconstant radicand the scale is itself a square.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace KorasRussell.PolynomialCover.Curves

variable {K L : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]

theorem scalar_square (c : K) : IsSquare (algebraMap K L c) :=
  (IsAlgClosed.isSquare c).map _

theorem scalar_divisor {P : K[X]} (hp : P ≠ 0) {U : L[X]} (h : U ∣ P.map (algebraMap K L)) :
    ∃ (d : L) (Q : K[X]), d ≠ 0 ∧ Q ≠ 0 ∧ U = C d * Q.map (algebraMap K L) := by
  induction hn₀ : P.natDegree using Nat.strong_induction_on generalizing P U with
  | ind n ih =>
    by_cases hn : P.natDegree = 0
    · obtain ⟨c, hc, he⟩ : ∃ c : K, c ≠ 0 ∧ P = C c :=
        ⟨_, fun h ↦ hp (by rw [eq_C_of_natDegree_eq_zero hn,h,map_zero]),
          eq_C_of_natDegree_eq_zero hn⟩
      rw [he,map_C] at h
      have hu := isUnit_of_dvd_unit h (((isUnit_iff_ne_zero.mpr hc).map (algebraMap K L)).map C)
      obtain ⟨d,hd,hu⟩ := Polynomial.isUnit_iff.mp hu
      exact ⟨d,1,hd.ne_zero,one_ne_zero,by rw [Polynomial.map_one,mul_one,hu]⟩
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P (by
      simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hn)
    obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr ha
    have hq : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hp)
    have hlt : Q.natDegree < n := by
      rw [← hn₀,hQ,natDegree_mul (prime_X_sub_C _).ne_zero hq,natDegree_X_sub_C]
      omega
    rw [hQ,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C] at h
    let x := algebraMap K L a
    by_cases hx : X - C x ∣ U
    · obtain ⟨V,rfl⟩ := hx
      obtain ⟨d,R,hd,hr,hV⟩ := ih _ hlt hq
        ((mul_dvd_mul_iff_left (prime_X_sub_C x).ne_zero).mp h) rfl
      refine ⟨d,(X-C a)*R,hd,mul_ne_zero (prime_X_sub_C a).ne_zero hr,?_⟩
      rw [hV,Polynomial.map_mul,Polynomial.map_sub,map_C,map_X,mul_left_comm]
    · have hcop := ((prime_X_sub_C x).irreducible.isRelPrime_iff_not_dvd.mpr hx).symm
      exact ih _ hlt hq (hcop.dvd_of_dvd_mul_left h) rfl

theorem square_of_scalar_mul {d b : L} {c : K}
    (h : d * algebraMap K L c = b) (hb : b ≠ 0) (hs : IsSquare b) : IsSquare d := by
  have hn : algebraMap K L c ≠ 0 := right_ne_zero_of_mul (h.symm ▸ hb)
  rw [← h] at hs
  simpa only [mul_div_cancel_right₀ _ hn] using hs.div (scalar_square c)

theorem scalar_norm [CharZero K] {P H : K[X]} (hp : Squarefree P) (hpos : 0 < P.natDegree)
    {U V : L[X]} (hc : IsCoprime U V) {d : L}
    (h : U^2 - P.map (algebraMap K L) * V^2 = C d * H.map (algebraMap K L)) :
    IsSquare d := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root P (by
    simpa only [Nat.cast_zero] using degree_ne_of_natDegree_ne hpos.ne')
  let x := algebraMap K L a
  change eval a P = 0 at ha
  have he (Q : K[X]) : eval x (Q.map (algebraMap K L)) = algebraMap K L (eval a Q) := by
    rw [eval_map,eval₂_at_apply]
  by_cases hu : eval x U = 0
  · have hv : eval x V ≠ 0 := by
      intro hv
      have hh := hc.map (evalRingHom x)
      change IsCoprime (eval x U) (eval x V) at hh
      rw [hu,hv,isCoprime_zero_left] at hh
      exact hh.ne_zero rfl
    have hder : eval a (derivative P) ≠ 0 := by
      have H := (PerfectField.separable_iff_squarefree.mpr hp).aeval_derivative_ne_zero
        (x := a) (by rwa [aeval_def,Algebra.algebraMap_self,eval₂_id])
      rwa [aeval_def,Algebra.algebraMap_self,eval₂_id] at H
    have hder' : algebraMap K L (eval a (derivative P)) ≠ 0 :=
      (map_eq_zero_iff _ (algebraMap K L).injective).not.mpr hder
    have H := congrArg (fun Q ↦ eval x (derivative Q)) h
    simp only [map_sub,derivative_mul,derivative_pow,derivative_C,derivative_map,eval_sub,
      eval_mul,eval_add,eval_pow,eval_C,he,hu,ha,map_zero,
      show 2-1 = (1 : ℕ) from rfl,pow_one,zero_mul,mul_zero,add_zero,zero_add,zero_sub] at H
    apply square_of_scalar_mul H.symm
    · exact neg_ne_zero.mpr (mul_ne_zero hder' (pow_ne_zero _ hv))
    · rw [← neg_mul,← map_neg]
      exact (scalar_square _).mul (by rw [sq]; exact ⟨_,rfl⟩)
  · have H := congrArg (eval x) h
    rw [eval_sub,eval_pow,eval_mul,he,ha,map_zero,zero_mul,sub_zero,
      eval_mul,eval_C,he] at H
    exact square_of_scalar_mul H.symm (pow_ne_zero _ hu) (by rw [sq]; exact ⟨_,rfl⟩)

end KorasRussell.PolynomialCover.Curves
