module

public import KorasRussell.Cylinders.Linear.AxisObstruction
public import KorasRussell.CyclicCovers.SpecialLocusPrime
public import KorasRussell.CyclicCovers.Projection
public import KorasRussell.CyclicCovers.Contact

/-!
# The hypersurface in an arbitrary polynomial presentation

The only data are the numerical hypotheses and an algebra equivalence.
The four marked functions, the singular plane, its projection and the
fibre properties are all derived from them.
-/

@[expose] public section
noncomputable section

open Polynomial
open KorasRussell.PolynomialCover
open KorasRussell.Cylinders.Linear

namespace KorasRussell.Cylinders.Separated

universe u

/-- A one-variable polynomial presentation with the cusp exponents ordered. -/
structure Presentation (k T : Type u) [Field k] [CommRing T] [Algebra k T]
    (p q d : ℕ) where
  hp : 2 ≤ p
  hpq : p < q
  hc : Nat.Coprime p q
  hd : 2 ≤ d
  change : Polynomial (KR k p q d) ≃ₐ[k] T[X]

namespace Presentation

variable {k T : Type u} [Field k] [CommRing T] [Algebra k T] {p q d : ℕ}
variable (M : Presentation k T p q d)

def x := M.change (C (KR.x k p q d))
def y := M.change (C (KR.y k p q d))
def z := M.change (C (KR.z k p q d))
def t := M.change (C (KR.t k p q d))

def locus : Ideal T[X] := Ideal.span {M.x, M.z, M.t}

include M in
theorem hq : 2 ≤ q := M.hp.trans M.hpq.le

include M in
theorem ppos : 0 < p := Nat.lt_of_lt_of_le (by decide) M.hp

include M in
theorem qpos : 0 < q := M.ppos.trans M.hpq

include M in
theorem dpos : 0 < d := Nat.lt_of_lt_of_le (by decide) M.hd

theorem equation : M.x + M.x^d*M.y + M.z^p + M.t^q = 0 := by
  have h := congrArg (fun a : KR k p q d => M.change (C a)) (KR.rel k p q d)
  simpa only [x,y,z,t,map_add,map_mul,map_pow,map_zero] using! h

theorem x_mem : M.x ∈ M.locus := Ideal.subset_span (by simp)

theorem z_mem : M.z ∈ M.locus := Ideal.subset_span (by simp)

theorem t_mem : M.t ∈ M.locus := Ideal.subset_span (by simp)

theorem x_square : M.x ∈ M.locus^2 := by
  have h := M.equation
  rw [add_assoc, add_assoc, add_eq_zero_iff_eq_neg] at h
  have hy : M.x^d * M.y ∈ M.locus^2 :=
    (M.locus^2).mul_mem_right _ ((Ideal.pow_le_pow_right M.hd) (Ideal.pow_mem_pow M.x_mem _))
  have hz : M.z^p ∈ M.locus^2 :=
    (Ideal.pow_le_pow_right M.hp) (Ideal.pow_mem_pow M.z_mem _)
  have ht : M.t^q ∈ M.locus^2 :=
    (Ideal.pow_le_pow_right M.hq) (Ideal.pow_mem_pow M.t_mem _)
  exact h.symm ▸ (M.locus^2).neg_mem ((M.locus^2).add_mem hy ((M.locus^2).add_mem hz ht))

def planeMap : T[X] →ₐ[k] k[X][X] :=
  (mapAlgHom (projectLine k p q d M.ppos M.qpos M.dpos)).comp M.change.symm.toAlgHom

theorem plane_surjective : Function.Surjective M.planeMap := by
  have h : Function.Surjective (projectLine k p q d M.ppos M.qpos M.dpos) := by
    intro f
    refine ⟨aeval (KR.y k p q d) f, ?_⟩
    rw [← aeval_algHom_apply, projectLine, KR.lift_y]
    simp
  exact (Polynomial.map_surjective (projectLine k p q d M.ppos M.qpos M.dpos).toRingHom h).comp
    M.change.symm.surjective

theorem plane_kernel : RingHom.ker M.planeMap.toRingHom = M.locus := by
  let ψ := mapRingHom (projectLine k p q d M.ppos M.qpos M.dpos).toRingHom
  have h : M.locus = (RingHom.ker ψ).map M.change.toRingEquiv.toRingHom := by
    dsimp only [ψ]
    rw [Polynomial.ker_mapRingHom, ker_projectLine, Ideal.map_span, Ideal.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton]
    rfl
  rw [h]
  ext F
  rw [Ideal.mem_map_iff_of_surjective _ M.change.surjective]
  constructor
  · intro hF
    exact ⟨M.change.symm F, hF, M.change.apply_symm_apply _⟩
  · rintro ⟨G, hG, rfl⟩
    change ψ (M.change.symm (M.change G)) = 0
    rw [M.change.symm_apply_apply]
    exact hG

theorem plane_zero (F : T[X]) : M.planeMap F = 0 ↔ F ∈ M.locus := by
  rw [← M.plane_kernel]
  rfl

theorem locus_prime : M.locus.IsPrime := by
  rw [← M.plane_kernel]
  exact RingHom.ker_isPrime _

theorem height [IsNoetherianRing T] : M.locus.height ≤ 2 := by
  have := M.locus_prime
  exact locus_height_le_two _ _ _ _ M.ppos M.qpos M.hd M.equation _ rfl

def cuspMap {ε : k} (hε : ε ^ q = -1) : T[X] →ₐ[k] Space k :=
  (mapAlgHom (specialMap p M.dpos hε)).comp M.change.symm.toAlgHom

def parameter (k : Type u) [Field k] : Space k := C (MvPolynomial.X 0)

theorem exceptional {ε : k} (hε : ε ^ q = -1) :
    Exceptional (M.cuspMap hε) M.x (parameter k) :=
  (special_fibre M.dpos hε M.hp M.hq M.hc).polynomial.change M.change

theorem cusp_z {ε : k} (hε : ε ^ q = -1) : M.cuspMap hε M.z = parameter k ^ q := by
  rw [z, cuspMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, M.change.symm_apply_apply,
    coe_mapAlgHom, map_C, AlgHom.coe_toRingHom]
  rw [show specialMap p M.dpos hε (KR.z k p q d) = MvPolynomial.X 0 ^ q from
    KR.lift_z _ _ _ _ _ _ _ _ _, map_pow]
  rfl

theorem cusp_t {ε : k} (hε : ε ^ q = -1) :
    M.cuspMap hε M.t = algebraMap k _ ε * parameter k ^ p := by
  rw [t, cuspMap, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, M.change.symm_apply_apply,
    coe_mapAlgHom, map_C, AlgHom.coe_toRingHom]
  rw [show specialMap p M.dpos hε (KR.t k p q d) =
      MvPolynomial.C ε * MvPolynomial.X 0 ^ p from KR.lift_t _ _ _ _ _ _ _ _ _, map_mul, map_pow]
  rfl

def changeMv : Base k p q d 1 ≃ₐ[k] T[X] :=
  ((MvPolynomial.uniqueAlgEquiv (KR k p q d) (Fin 1)).restrictScalars k).trans M.change

theorem changeMv_x : M.changeMv (marked k p q d 1) = M.x := by
  rw [changeMv, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply, marked,
    MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_C]
  rfl

variable [IsAlgClosed k]

include M in
theorem coefficients :
    IsDomain T ∧ UniqueFactorizationMonoid T ∧ IsNoetherianRing T ∧
      ∀ a : T, IsUnit a ↔ ∃ c : k, c ≠ 0 ∧ algebraMap k T c = a :=
  coefficient_properties p q d 1 M.ppos M.hc M.dpos M.changeMv

theorem x_prime : Prime M.x := by
  have hu := (base_factoriality k p q d 1 M.ppos M.hc M.dpos).2.2.2 0
  rw [map_zero] at hu
  rw [← M.changeMv_x]
  exact (MulEquiv.prime_iff M.changeMv).mpr ((congrArg Prime (sub_zero (marked k p q d 1))).mp hu)

theorem contact [IsDomain T] (Q : k[X]) (hQ : 2 ≤ Q.natDegree) (H F G : T[X])
    (hd : aeval H (derivative Q) ∈ M.locus) (hF : F ∈ M.locus) (hG : G ∈ M.locus) :
    M.x ≠ aeval H Q + F*G := by
  have hQ' : Q ≠ 0 := ne_zero_of_natDegree_gt (show 0 < Q.natDegree by omega)
  have := (pullback_of_equiv p q d 1 M.changeMv M.changeMv_x Q M.ppos M.hc M.dpos hQ').2.1
  exact contact_of_factorial M.x Q hQ _ M.locus_prime.ne_top H F G hd hF hG

end Presentation
end KorasRussell.Cylinders.Separated
