module

public import KorasRussell.Transport.Subring

/-! # The powers of the parameter and the observed subalgebras -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Quadric Approx Filter Topology

/-- Positive exponents for a single transition. -/
structure Powers where
  m : ℕ
  e : ℕ
  j : ℕ
  hm : 0 < m
  he : 0 < e
  hj : 0 < j
  balance : m+j = 2*e

def Powers.n (P : Powers) := P.m + 2*P.e

theorem powers_exist {j n : ℕ} (hj : Odd j) (hn : Odd n) (hlt : j < n) (h : 4 ∣ n+j) :
    ∃ P : Powers, P.j = j ∧ P.n = n := by
  obtain ⟨i,hi⟩ := hj
  obtain ⟨l,hl⟩ := hn
  refine ⟨⟨(n-j)/2, (n+j)/4, j, by omega, by omega, by omega, by omega⟩, rfl, ?_⟩
  simp only [Powers.n]
  omega

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

theorem Powers.ac (P : Powers) (t : R) : t^P.m * t^P.j = (t^P.e)^2 := by
  rw [← pow_add, ← pow_mul, Nat.mul_comm P.e, P.balance]

theorem Powers.ab (P : Powers) (t : R) : t^P.m * (t^P.e)^2 = t^P.n := by
  rw [← pow_mul, Nat.mul_comm P.e, ← pow_add, Powers.n]

theorem powers_unit {t s : R} (h : t*s=1) (n : ℕ) : t^n*s^n = 1 := by
  rw [← mul_pow, h, one_pow]

theorem positive_power (M : Parameter k R) {n : ℕ} (h : 0 < n) : M.t^n ∈ M.ball 1 :=
  M.ball_mono h ⟨1, M.O.one_mem, (mul_one _).symm⟩

def Patch.input (p : Patch R) (P : Powers) (t : R) := p.N (t^P.m) (t^P.e) 1
def Patch.output (p : Patch R) (P : Powers) (t s : R) := p.out (t^P.e) (s^P.e) (t^P.j)
def Patch.obstruction (p : Patch R) (P : Powers) (t s : R) :=
  p.conductor (t^P.e) (s^P.e) (t^P.j)

theorem Patch.map_input (p : Patch R) (P : Powers) (t : R)
    {D : Type*} [CommRing D] (g : R →+* D) :
    (p.input P t).map g = (p.map g).input P (g t) := by
  rw [input,map_N,map_one,map_pow,map_pow]
  rfl

theorem Patch.map_output (p : Patch R) (P : Powers) (t s : R)
    {D : Type*} [CommRing D] (g : R →+* D) :
    (p.output P t s).map g = (p.map g).output P (g t) (g s) := by
  ext <;> simp [output, out, Frame.map, Frame.lower, target, shear, Patch.map, map_ofNat]

/-- Collect the observed entries of the matrix and one of the scalars. -/
def Observes (S : Subalgebra k R) (t s : R) (p : Frame R) (z : R) : Prop :=
  t ∈ S ∧ s ∈ S ∧ p.d ∈ S ∧ p.x ∈ S ∧ p.v ∈ S ∧ z ∈ S

theorem Observes.mono {S U : Subalgebra k R} {t s z : R} {p : Frame R}
    (h : Observes S t s p z) (he : S ≤ U) : Observes U t s p z := by
  obtain ⟨a,b,c,d,e,f⟩ := h
  exact ⟨he a, he b, he c, he d, he e, he f⟩

variable [TopologicalSpace R] [IsTopologicalRing R]

def observations (k : Type*) [CommRing k] [Algebra k R]
    (t s : R) (p : Frame R) (z : R) : Subalgebra k R :=
  (Algebra.adjoin k ({t,s,p.d,p.x,p.v,z} : Set R)).topologicalClosure

theorem observed (k : Type*) [CommRing k] [Algebra k R] (t s : R) (p : Frame R) (z : R) :
    Observes (observations k t s p z) t s p z := by
  apply Observes.mono _ (Subalgebra.le_topologicalClosure _)
  exact ⟨Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp),
    Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp),
    Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp)⟩

theorem observations_closed (k : Type*) [CommRing k] [Algebra k R]
    (t s : R) (p : Frame R) (z : R) :
    IsClosed (observations k t s p z : Set R) := Subalgebra.isClosed_topologicalClosure _

theorem Observes.le {S : Subalgebra k R} {t s z : R} {p : Frame R}
    (h : Observes S t s p z) (hs : IsClosed (S : Set R)) :
    observations k t s p z ≤ S := by
  apply Subalgebra.topologicalClosure_minimal _ hs
  apply Algebra.adjoin_le
  obtain ⟨a,b,c,d,e,f⟩ := h
  intro r hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem IntegralPatch.eventually_dense {M : Parameter k R} {p : Patch R}
    (hp : IntegralPatch M p) (hM : M.Compatible)
    (S : ℕ → Subalgebra k R) (hS : ∀ i, IsClosed (S i : Set R))
    (ht : ∀ i, M.t ∈ S i) (hs : ∀ i, M.s ∈ S i) (h : ∀ a : R, a ∈ limits S) :
    ∀ᶠ i in atTop, ∀ a : R, a ∈ S i := by
  filter_upwards [hM.eventually_first hp.x (h _), hM.eventually_first hp.z (h _),
    hM.eventually_first hp.v (h _), hM.eventually_first hp.h (h _),
    hM.eventually_first hp.j (h _)] with i hx hz hv hh hj
  have ht' : M.t ∈ firstResidues M (S i) :=
    ⟨M.integral,M.t,ht i,0,M.O.zero_mem,by simp⟩
  have hO := hp.span _ ht' hx hz hv hh hj
  exact hM.full_of_integral (hS i) (ht i) (hs i) (fun _ ha => (hO ha).2)

end KorasRussell.Stable
