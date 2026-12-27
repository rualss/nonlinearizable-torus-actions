module

public import KorasRussell.Transport.FreeScalar

/-!
# The open transition and globalization for every odd exponent

The construction starts with the actual hypersurface, chooses the
perturbation in the smaller algebra, recovers the missing variable
and extracts one honest open map. It then applies finite-order gluing
with the polynomial target in each congruence class.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.Stable
open Quadric Approx Filter Topology

section Central

variable {k A R : Type*} [Field k] [CharZero k] [CommRing A] [CommRing R]
  [Algebra k A] [Algebra k R] [TopologicalSpace R] [IsTopologicalRing R]
  {E : Evaluation k A R} {M : Parameter k R}

/-- The two-variable matrix transfer on the localized completion. -/
theorem central (hM : M.Compatible) (ht : E.f E.t = M.t) (hs : E.f E.s = M.s)
    (P : Powers) (p : Surface R) (hx : p.x ∈ M.O) (hy : p.y ∈ M.O) (hz : p.z ∈ M.O)
    (h : ∀ w : R, E.Reach (E.t^P.n) {p.source (M.t^P.m) (M.t^P.e) with w := w}) :
    E.Reach (E.t^P.j) {p.destination (M.t^P.j) with u := p.z} := by
  have hp := Contains.with_y hx hy hz
  obtain ⟨L,N,q,H⟩ := submodel (M := M) (p := p.patch) hx hz hp.v hp.h hp.j
  obtain ⟨I, f, he, hf, ha⟩ := H.choose_input P
  have hseq := I.reached H hM ht hs h ha
  have hout := I.output H.contains H.t_mem H.s_mem M.ts hf he
  have hr := hout.reach_factor H hM ht hs hseq
  exact Output.remove_shear hM ht hs hy (Output.unscale_factor ht hs hr)

end Central

/-- An integral homomorphism generating off the parameter and inducing
the identity on the marked functions of the exceptional fibre. -/
theorem transition (k : Type*) [Field k] [CharZero k] (P : Powers) :
    OpenStep k P.j P.n := by
  have hn : 0 < P.n := Nat.add_pos_left P.hm _
  obtain ⟨p,hz,hx,hy⟩ := lift_surface k P.n hn
  let q := p.map (ρ k P.n).toRingHom
  let M := filtration k P.n
  have H := real k P.n
  have h : ∀ w : Laurent k P.n, (ev k P.n).Reach ((ev k P.n).t^P.n)
      {q.source (M.t^P.m) (M.t^P.e) with w := w} := by
    rw [← show (ev k P.n).f (ev k P.n).t = M.t from H.actual]
    exact input P.hm P.he rfl p hz hx hy
  have ho := central H.compatible H.actual H.inv P q
    (show q.x ∈ M.O from ⟨p.x,rfl⟩) (show q.y ∈ M.O from ⟨p.y,rfl⟩)
    (show q.z ∈ M.O from ⟨p.z,rfl⟩) h
  apply output hn P.hj p hz hx hy (u := q.z)
  rw [H.actual]
  exact ho

/-- Unconditional globalization, including the reduction of all three
base functions independently of the two new variables. -/
theorem odd_step (k : Type*) [Field k] [CharZero k] (n : ℕ) (hn : Odd n) :
    Step k 1 n := by
  refine odd_of_transitions ?_ n hn
  intro j m hj hm hlt h
  obtain ⟨P,rfl,rfl⟩ := powers_exist hj hm hlt h
  exact transition k P

end KorasRussell.Stable
