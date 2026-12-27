module

public import KorasRussell.CyclicCovers.ContactCriterion
public import KorasRussell.CyclicCovers.LocalizedCover

/-!
# Ordinary local contact obstructions

A critical value of a polynomial in a regular function cannot differ
from the marked parameter by a product of two functions vanishing at
the point. The proof works in the ordinary local ring at every prime.
-/

@[expose] public section

open Polynomial IsLocalRing

namespace KorasRussell.PolynomialCover

variable {K : Type*} [Field K]

/-- A general contact obstruction from factoriality of a monogenic
extension, independent of the choice of Koras–Russell generators. -/
theorem contact_of_factorial {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (x : R) (Q : K[X]) (hQ : 2 ≤ Q.natDegree) [UniqueFactorizationMonoid (Pullback Q x)]
    (I : Ideal R) (hI : I ≠ ⊤) (H F G : R) (hd : aeval H (derivative Q) ∈ I)
    (hF : F ∈ I) (hG : G ∈ I) :
    x ≠ aeval H Q + F * G := by
  intro he
  let g := Q.map (algebraMap K R) - C x
  have hg : 2 ≤ g.natDegree := by
    unfold g
    rw [natDegree_sub_C, natDegree_map]
    exact hQ
  have : UniqueFactorizationMonoid (AdjoinRoot g) := ‹UniqueFactorizationMonoid (Pullback Q x)›
  have := AdjoinRoot.nontrivial g (natDegree_pos_iff_degree_pos.mp (by omega)).ne'
  have := NoZeroDivisors.to_isDomain (AdjoinRoot g)
  have heval : eval H g = (-F) * G := by
    unfold g
    rw [eval_sub, eval_C, eval_map, ← aeval_def, he]
    ring
  apply derivative_notMem_of_factorization g H (-F) G heval (eval_ne_zero_of_domain g hg H)
    I hI (I.neg_mem hF) hG
  unfold g
  rw [map_sub, derivative_C, sub_zero, derivative_map, eval_map, ← aeval_def]
  exact hd

/-- The criterion over the ordinary localization of any base with
factorial pullback. -/
theorem contact_atPrime_of_factorial {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (x : R) (Q : K[X]) (hQ : 2 ≤ Q.natDegree) [UniqueFactorizationMonoid (Pullback Q x)]
    (P : Ideal R) [P.IsPrime] (H F G : Localization.AtPrime P)
    (hder : aeval H (derivative Q) ∈ maximalIdeal (Localization.AtPrime P))
    (hF : F ∈ maximalIdeal (Localization.AtPrime P))
    (hG : G ∈ maximalIdeal (Localization.AtPrime P)) :
    algebraMap R (Localization.AtPrime P) x ≠ aeval H Q + F * G := by
  have := localized_pullback_factorial P.primeCompl (Localization.AtPrime P) Q x
  exact contact_of_factorial _ Q hQ _ (maximalIdeal.isMaximal _).ne_top H F G hder hF hG

/-- The criterion applies to every model of the local ring. -/
theorem contact_localization {R : Type*} [CommRing R] [IsDomain R] [Algebra K R]
    (x : R) (Q : K[X]) (hQ : 2 ≤ Q.natDegree) [UniqueFactorizationMonoid (Pullback Q x)]
    (P : Ideal R) [P.IsPrime] {S : Type*} [CommRing S] [Algebra R S] [Algebra K S]
    [IsScalarTower K R S] [IsLocalization.AtPrime S P] [IsLocalRing S]
    (H F G : S) (hder : aeval H (derivative Q) ∈ maximalIdeal S)
    (hF : F ∈ maximalIdeal S) (hG : G ∈ maximalIdeal S) :
    algebraMap R S x ≠ aeval H Q + F * G := by
  have := IsLocalization.isDomain_of_atPrime S P
  have := localized_pullback_factorial P.primeCompl S Q x
  exact contact_of_factorial _ Q hQ _ (maximalIdeal.isMaximal _).ne_top H F G hder hF hG

variable [IsAlgClosed K] (p q d k : ℕ)

/-- At every prime of a Koras–Russell cylinder, a critical polynomial
value cannot differ from `x` by a product of two nonunits. -/
theorem local_contact (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (P : Ideal (Base K p q d k)) [P.IsPrime] (Q : K[X]) (hQ : 2 ≤ Q.natDegree)
    (H F G : Localization.AtPrime P)
    (hder : aeval H (derivative Q) ∈ maximalIdeal (Localization.AtPrime P))
    (hF : F ∈ maximalIdeal (Localization.AtPrime P))
    (hG : G ∈ maximalIdeal (Localization.AtPrime P)) :
    algebraMap _ (Localization.AtPrime P) (marked K p q d k) ≠ aeval H Q + F * G := by
  have := (base_factoriality K p q d k hp hc hd).1
  have hQ' := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  have := (pullback_factoriality p q d k Q hp hc hd hQ').2.1
  let : CommRing (Localization.AtPrime P) :=
    @OreLocalization.instCommRing (Base K p q d k) inferInstance P.primeCompl inferInstance
  exact contact_localization (R := Base K p q d k) (S := Localization.AtPrime P)
    (marked K p q d k) Q hQ P H F G hder hF hG

/-- The power obstruction holds in the local ring at every prime, in
particular at every point of the singular locus of the special fibre. -/
theorem local_power_contact (hp : 0 < p) (hc : Nat.Coprime p q) (hd : 0 < d)
    (P : Ideal (Base K p q d k)) [P.IsPrime] (m : ℕ) (hm : 2 ≤ m)
    (H F G : Localization.AtPrime P)
    (hH : H ∈ maximalIdeal (Localization.AtPrime P))
    (hF : F ∈ maximalIdeal (Localization.AtPrime P))
    (hG : G ∈ maximalIdeal (Localization.AtPrime P)) :
    algebraMap _ (Localization.AtPrime P) (marked K p q d k) ≠ H ^ m + F * G := by
  have hder : aeval H (derivative (X ^ m : K[X])) ∈ maximalIdeal (Localization.AtPrime P) := by
    rw [derivative_X_pow, map_mul, map_pow, aeval_X]
    exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hH _ (by omega))
  simpa only [map_pow, aeval_X] using local_contact p q d k hp hc hd P (X ^ m)
    (by rw [natDegree_X_pow]; exact hm) H F G hder hF hG

end KorasRussell.PolynomialCover
