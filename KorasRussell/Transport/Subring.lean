module

public import KorasRussell.Transport.OutputDensity
public import KorasRussell.Approximation.Limits

/-!
# Restriction to the intermediate ring

Only X, Z, V, H, J and the parameter are used to generate the smaller
integral algebra. We equip its localization with its own topology.
Continuity into the original ring is enough, and no assertion about
equality of the two induced filtrations is used.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

open Approx Filter Topology

variable {k D : Type*} [CommRing k] [CommRing D] [Algebra k D]

def invertAt (B : Subalgebra k D) (t : D) (ht : t ∈ B) : Subalgebra k D where
  carrier := {x | ∃ n : ℕ, t^n*x ∈ B}
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact B.algebraMap_mem _⟩
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨m+n, ?_⟩
    rw [pow_add,mul_add,mul_assoc,mul_assoc, mul_left_comm _ (t^n) a]
    exact B.add_mem (B.mul_mem (B.pow_mem ht _) hm) (B.mul_mem (B.pow_mem ht _) hn)
  mul_mem' := by
    rintro a b ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨m+n, by rw [pow_add, mul_mul_mul_comm]; exact B.mul_mem hm hn⟩

/-- Identification of parameters and marked functions, with an explicit
generation assertion in the smaller integral algebra. -/
structure Submodel (M : Parameter k D) (p : Patch D) (L : Subalgebra k D)
    (N : Parameter k L) (q : Patch L) : Prop where
  t : (N.t:D) = M.t
  s : (N.s:D) = M.s
  incl : ∀ a ∈ N.O, (a:D) ∈ M.O
  eq : q.map L.val.toRingHom = p
  span : IntegralPatch N q

theorem submodel {M : Parameter k D} {p : Patch D}
    (hx : p.x ∈ M.O) (hz : p.z ∈ M.O) (hv : p.v ∈ M.O)
    (hh : p.h ∈ M.O) (hj : p.j ∈ M.O) :
    ∃ (L : Subalgebra k D) (N : Parameter k L) (q : Patch L), Submodel M p L N q := by
  let B := Algebra.adjoin k ({M.t,p.x,p.z,p.v,p.h,p.j} : Set D)
  have htB : M.t ∈ B := Algebra.subset_adjoin (by simp)
  have hxB : p.x ∈ B := Algebra.subset_adjoin (by simp)
  have hzB : p.z ∈ B := Algebra.subset_adjoin (by simp)
  have hvB : p.v ∈ B := Algebra.subset_adjoin (by simp)
  have hhB : p.h ∈ B := Algebra.subset_adjoin (by simp)
  have hjB : p.j ∈ B := Algebra.subset_adjoin (by simp)
  have hB : B ≤ M.O := by
    apply Algebra.adjoin_le
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact M.integral
    · exact hx
    · exact hz
    · exact hv
    · exact hh
    · exact hj
  let L := invertAt B M.t htB
  have hL : B ≤ L := fun a ha => ⟨0, by rw [pow_zero, one_mul]; exact ha⟩
  let r : L := ⟨M.t,hL htB⟩
  let s : L := ⟨M.s,⟨1,by rw [pow_one,M.ts]; exact B.one_mem⟩⟩
  let N : Parameter k L :=
    ⟨r,s,Subtype.ext M.ts,B.comap L.val,htB,fun a => a.property⟩
  let q : Patch L := ⟨⟨p.x,hL hxB⟩,⟨p.z,hL hzB⟩,⟨p.v,hL hvB⟩,
    ⟨p.h,hL hhB⟩,⟨p.j,hL hjB⟩,Subtype.ext p.xv,Subtype.ext p.xh,
    Subtype.ext p.xj,Subtype.ext p.zh,Subtype.ext p.zj,Subtype.ext p.vj⟩
  refine ⟨L, N, q, rfl, rfl, (fun _ ha => hB ha), rfl,
    hxB,hzB,hvB,hhB,hjB,?_⟩
  intro U ht h₁ h₂ h₃ h₄ h₅ a ha
  have HU : B ≤ U.map L.val := by
    apply Algebra.adjoin_le
    intro x h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_,ht,rfl⟩
    · exact ⟨_,h₁,rfl⟩
    · exact ⟨_,h₂,rfl⟩
    · exact ⟨_,h₃,rfl⟩
    · exact ⟨_,h₄,rfl⟩
    · exact ⟨_,h₅,rfl⟩
  obtain ⟨b,hb,he⟩ := HU (show a.val ∈ B from ha)
  exact (show b = a from Subtype.ext he) ▸ hb

namespace Submodel

variable {M : Parameter k D} {p : Patch D} {L : Subalgebra k D}
  {N : Parameter k L} {q : Patch L}

theorem map_ball (H : Submodel M p L N q) {n : ℕ} {a : L} (ha : a ∈ N.ball n) :
    (a:D) ∈ M.ball n := by
  obtain ⟨z,hz,rfl⟩ := ha
  exact ⟨_, H.incl _ hz, by rw [← H.t]; rfl⟩

theorem continuous [TopologicalSpace D] (H : Submodel M p L N q) (hM : M.Compatible) :
    letI := N.topology
    Continuous (L.val : L →ₐ[k] D) := by
  let _ := N.topology
  rw [continuous_iff_continuousAt]
  intro a
  rw [ContinuousAt, (hM _).tendsto_right_iff]
  intro n _
  filter_upwards [N.compatible.near a n] with b hb
  exact H.map_ball hb

end Submodel
end KorasRussell.Stable
