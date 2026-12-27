module

public import KorasRussell.Cylinders.Separated.FirstLine
public import KorasRussell.Cylinders.Separated.TraceProjection

/-!
# Constant transverse coefficients on a vertical plane

The induced derivative kills both successive generators of the
conormal module. Modulo the corresponding ideals the two coordinates
are constant polynomials in the free variable. This makes the traces
nonzero on the special fibre.
-/

public section
noncomputable section

open Polynomial

namespace KorasRussell.Cylinders.Separated.Presentation

universe u

variable {k T : Type u} [Field k] [CharZero k] [CommRing T] [Algebra k T]
variable {p q d : ℕ} (M : Presentation k T p q d)
variable {a b : T} {P : T[X]}

theorem derivative_z_square (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    derivative M.z ∈ M.locus^2 := by
  obtain ⟨r, hr, s, hs, he⟩ := Submodule.mem_sup.mp (M.derivative_z_line hm hp hx h)
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp hs
  have hd : translation k T M.z - v*M.z ∈ M.locus^2 := by
    change derivative M.z - v*M.z ∈ M.locus^2
    rwa [← he, hv, mul_comm M.z, add_sub_cancel_right]
  have hi := M.plane_stable h
  have hu := invariant_line M.locus_prime hi hi.square (translation_nilpotent k T)
    (fun _ => M.z_cancel) hd
  rw [← he, hv]
  apply (M.locus^2).add_mem hr
  rw [pow_two]
  exact Ideal.mul_mem_mul M.z_mem hu

theorem derivative_t_line (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    derivative M.t ∈ M.firstLine := by
  have hi := M.plane_stable h
  obtain ⟨r,s,u,he⟩ := M.decompose (a := derivative M.t) (hi _ M.t_mem)
  have hd : translation k T M.t - u*M.t ∈ M.firstLine := by
    change derivative M.t - u*M.t ∈ M.firstLine
    rw [he, ← add_assoc, add_sub_cancel_right]
    exact M.firstLine.add_mem (M.firstLine.mul_mem_left _ (M.square_firstLine M.x_square))
      (M.firstLine.mul_mem_left _ M.z_firstLine)
  have hu := invariant_line M.locus_prime hi (M.firstLine_stable hm hp hx h)
    (translation_nilpotent k T) (fun _ => M.t_cancel) hd
  have hh : u*M.t ∈ M.locus^2 := by rw [pow_two]; exact Ideal.mul_mem_mul hu M.t_mem
  have ht := M.firstLine.add_mem hd (M.square_firstLine hh)
  rw [sub_add_cancel] at ht
  exact ht

theorem z_coefficients (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    ∀ i, 0 < i → C (M.z.coeff i) ∈ M.locus^2 :=
  (M.plane_stable h).square.positive_coefficients (M.derivative_z_square hm hp hx h)

theorem t_coefficients (hm : P.Monic) (hp : 0 < P.natDegree)
    (hx : M.x = form a b P) (h : (M.locus.comap C).map C = M.locus) :
    ∀ i, 0 < i → C (M.t.coeff i) ∈ M.firstLine :=
  (M.firstLine_stable hm hp hx h).positive_coefficients (M.derivative_t_line hm hp hx h)

end KorasRussell.Cylinders.Separated.Presentation
