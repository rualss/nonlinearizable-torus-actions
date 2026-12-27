module

public import KorasRussell.Transport.Estimates

/-! # The finite algebra on the output conductor -/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable

variable {k Q : Type*} [CommRing k] [CommRing Q] [Algebra k Q]

/-- Adjoin the two normalized quantities. The finiteness assertion and
the two error estimates are part of the conclusion. -/
theorem output_extension (B : Subalgebra k Q) {n : ℕ} (hn : 0 < n)
    (t V A c X U J r L i G ci : Q)
    (ht : t ∈ B) (hV : V ∈ B) (hA : A ∈ B) (hC : c ∈ B)
    (hX : X ∈ B) (hU : U ∈ B) (hJ : J ∈ B) (hI : i ∈ B)
    (hi : 2*i = 1) (ha : ∃ a ∈ B, A = t*a) (hc : ∃ a ∈ B, c = t*a)
    (hv : V*(V-1)^2 = -(c*r)*J)
    (hl : (L-A-r)^2 = 4*A*r) (hL : L*(V^2+r) = A*V)
    (hu : G*U = -c) (hx : X = U+c*V) (hj : X*J = (V-1)^2)
    (hg : ∃ a ∈ B, G*c^n = t*a) (he : G*(V^2+r) = V)
    (hL' : L = A*G) (hci : c * ci = 1) :
    let I := G*(1+r)^(2*n)
    let l := G*correction A I r i n*ci
    ∃ (T : Subalgebra B Q), Module.Finite B T ∧
      ∃ u e d y : T, (u:Q) = t ∧
      e ∈ (Ideal.span {u}).radical ∧ d ∈ (Ideal.span {u}).radical ∧
      (e:Q) = guess L I - V ∧ (d:Q) = 1-l*(2*c*V + U) ∧ (y:Q) = c*l := by
  let T := Algebra.adjoin B ({r,L} : Set Q)
  have mem {a : Q} (h : a ∈ B) : a ∈ T := T.algebraMap_mem ⟨a,h⟩
  let t' : T := ⟨t,mem ht⟩
  let v' : T := ⟨V,mem hV⟩
  let A' : T := ⟨A,mem hA⟩
  let c' : T := ⟨c,mem hC⟩
  let X' : T := ⟨X,mem hX⟩
  let U' : T := ⟨U,mem hU⟩
  let J' : T := ⟨J,mem hJ⟩
  let i' : T := ⟨i,mem hI⟩
  let r' : T := ⟨r,Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let L' : T := ⟨L,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  obtain ⟨a,ma,ea⟩ := ha
  obtain ⟨b,mb,eb⟩ := hc
  obtain ⟨z,mz,ez⟩ := hg
  have H := finite_estimates T.val.toRingHom hn t' v' A' c' X' U' J' r' L' i' G ci
    (Subtype.ext hi) ⟨⟨a,mem ma⟩,Subtype.ext ea⟩ ⟨⟨b,mem mb⟩,Subtype.ext eb⟩
    (Subtype.ext hv) (Subtype.ext hl) (Subtype.ext hL) hu (Subtype.ext hx)
    (Subtype.ext hj) ⟨⟨z,mem mz⟩,ez⟩ he hL' hci
  obtain ⟨e,d,y,h₁,h₂,h₃,h₄,h₅⟩ := H
  exact ⟨T,finite_pair B hA hV hl hL,t',e,d,y,rfl,h₁,h₂,h₃,h₄,h₅⟩

end KorasRussell.Stable
