module

public import Torus.Special
public import Torus.Linear

/-!
# The branch polynomial is not a coordinate

There are two distinct weight arguments. The first, on the auxiliary
polynomial ring, detects divisibility by x. The second isolates x v as the
leading form and traps all the relevant kernels in a proper subalgebra.
-/

@[expose] public section

noncomputable section
namespace Torus.Local
open MvPolynomial Weight

variable {e : ℕ}

private theorem exceptional {δ : Diff B} (hd : LocNil δ) (hne : δ ≠ 0)
    (dx : δ x = 0) (dz : δ z = 0) {a : B}
    (ha : δ a = 0) (hp : p ∣ a) : a = 0 := by
  by_contra hn
  obtain ⟨b,hb⟩ := hp
  rw [hb] at ha hn
  have hh := (hd.factors (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) ha).1
  rw [p, map_add, sq, Diff.prod δ z z, dz, zero_mul, mul_zero, add_zero, add_zero] at hh
  obtain ⟨dy,du⟩ := hd.factors yn un hh
  apply hne
  apply derivation_ext
  intro i
  fin_cases i
  · exact dx
  · exact dy
  · exact dz
  · exact du

/-- Lemma 3. No negative powers of x occur in the kernel. -/
theorem kernel (he : 0 < e) {D : Diff B} (hd : LocNil D) (hne : D ≠ 0)
    (dx : D x = 0) (dv : D (v e) = 0) {a : B} (ha : D a = 0) :
    a ∈ (σ e).range := by
  obtain ⟨E,hE,hn,ex,ez,hpull⟩ := pullback e hd hne dx dv
  obtain ⟨δ,_,hδ,hnδ,_,lead⟩ := leading specialWeight hE hn
  have dz : δ z = 0 := by
    have hh := lead 0 z (special_low z) ez
    rwa [special_piece, εz] at hh
  have dd : δ x = 0 := by
    have hh := isWeightedHomogeneous_X ℂ specialWeight 0
    simpa only [x, piece, hh.weightedHomogeneousComponent_same] using lead _ _ (below_hom hh) ex
  obtain ⟨n,hna⟩ := clear e a
  induction n with
  | zero => simpa using hna
  | succ n ih =>
    obtain ⟨q,hq⟩ := hna
    change σ e q = x^(n+1)*a at hq
    have hq₀ : ε (σ e q) = 0 := by simp [hq]
    have eq : E q = 0 := hpull q (by rw [hq]; simp [ha, Derivation.leibniz_pow, dx])
    have dq := lead 0 q (special_low q) eq
    rw [special_piece] at dq
    have hz := exceptional hδ hnδ dd dz dq (fibre_relation he hq₀)
    have hdiv := mod_x q
    rw [hz, sub_zero] at hdiv
    obtain ⟨r,rfl⟩ := hdiv
    rw [map_mul, σx, pow_succ', mul_assoc] at hq
    exact ih ⟨r,mul_left_cancel₀ xn hq⟩

def wt (e : ℕ) : Fin 4 → ℤ := ![-5,-4*(e:ℤ),3*(e:ℤ),10*(e:ℤ)]

section
variable (e)

theorem wx : IsWeightedHomogeneous (wt e) x (-5) := isWeightedHomogeneous_X ℂ _ 0
theorem wy : IsWeightedHomogeneous (wt e) y (-4*e) := isWeightedHomogeneous_X ℂ _ 1
theorem wz : IsWeightedHomogeneous (wt e) z (3*e) := isWeightedHomogeneous_X ℂ _ 2
theorem wu : IsWeightedHomogeneous (wt e) u (10*e) := isWeightedHomogeneous_X ℂ _ 3

theorem wp : IsWeightedHomogeneous (wt e) p (6*e) := by
  apply IsWeightedHomogeneous.add
  · convert (wy e).mul (wu e) using 1; omega
  · convert (wz e).pow 2 using 1; simp; omega

theorem wv : IsWeightedHomogeneous (wt e) (v e) (-2*e) := by
  apply IsWeightedHomogeneous.add
  · convert ((wx e).pow e).mul (wz e) using 1; simp; ring
  · convert ((wy e).pow 2).mul (wp e) using 1; simp; ring

theorem ww : IsWeightedHomogeneous (wt e) (w e) 0 := by
  have ht : IsWeightedHomogeneous (wt e) (2:B) 0 := by
    simpa only [map_ofNat] using (isWeightedHomogeneous_C (R := ℂ) (wt e) 2)
  apply IsWeightedHomogeneous.sub
  · apply IsWeightedHomogeneous.sub
    · convert ((wx e).pow (2*e)).mul (wu e) using 1; simp; ring
    · convert ((((ht.mul ((wx e).pow e)).mul (wy e)).mul (wz e)).mul (wp e)) using 1
      simp; ring
  · convert ((wy e).pow 3).mul ((wp e).pow 2) using 1; simp; ring

theorem range_low : (σ e).range ≤ low (wt e) := by
  rintro _ ⟨q,rfl⟩
  change σ e q ∈ low (wt e)
  induction q using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, AlgHom.commutes]; exact (low _).algebraMap_mem c
  | add _ _ h k => rw [map_add]; exact (low _).add_mem h k
  | mul_X _ i h =>
    rw [map_mul]
    apply (low _).mul_mem h
    fin_cases i
    · change σ e x ∈ _
      rw [σx]; exact low_mem (wx e) (by omega)
    · change σ e y ∈ _
      rw [σy]; exact low_mem (wy e) (by omega)
    · change σ e z ∈ _
      rw [σz]; exact low_mem (wv e) (by omega)
    · change σ e u ∈ _
      rw [σu]; exact low_mem (ww e) (by omega)
end

theorem F_leading (he : 3 ≤ e) :
    Below (wt e) (F e) (-5 + -2*e) ∧ piece (wt e) (-5 + -2*e) (F e) = x*v e := by
  change Below _ (y+x*v e) _ ∧ piece _ _ (y+x*v e) = _
  have hx := (wx e).mul (wv e)
  have hy := below_hom (wy e)
  exact ⟨(hy.mono (by omega)).add (below_hom hx), by
    rw [map_add, hy _ (by omega), zero_add]; exact hx.weightedHomogeneousComponent_same⟩

theorem all_kernels_low (he : 3 ≤ e) {D : Diff B} (hd : LocNil D)
    (hne : D ≠ 0) (hf : D (F e) = 0) {a : B} (ha : D a = 0) :
    a ∈ low (wt e) := by
  obtain ⟨E,_,hE,hn,_,lead⟩ := leading (wt e) hd hne
  obtain ⟨hl,ht⟩ := F_leading he
  have hh := lead _ _ hl hf
  rw [ht] at hh
  obtain ⟨ex,ev⟩ := hE.factors xn (vn e) hh
  by_cases haz : a = 0
  · rw [haz]; exact (low _).zero_mem
  obtain ⟨m,hm,hm'⟩ := has_top (wt e) haz
  have hmem := range_low e (kernel (by omega) hE hn ex ev (lead m a hm ha))
  apply hm.mono
  by_contra! h
  exact high_out (weightedHomogeneousComponent_isWeightedHomogeneous _ _) h hm' hmem

end Torus.Local

namespace Torus
open MvPolynomial Weight Local

/-- Proposition 3. The proof only needs e ≥ 3. -/
theorem noncoordinate {e : ℕ} (he : 3 ≤ e) : ¬ IsCoordinate (F e) := by
  rintro ⟨j,i,hi⟩
  have hx (k : Fin 4) : j (X k) ∈ low (wt e) := by
    obtain ⟨l,hli,hlk⟩ : ∃ l : Fin 4, i ≠ l ∧ k ≠ l := by
      fin_cases i <;> fin_cases k <;> decide
    obtain ⟨D,hd,hn,h⟩ := partial_at j l
    exact all_kernels_low he hd hn (hi ▸ h i hli) (h k hlk)
  apply high_out (wz e) (by omega) zn
  obtain ⟨q,hq⟩ := j.surjective z
  rw [← hq]
  clear hq
  induction q using MvPolynomial.induction_on with
  | C c => rw [← algebraMap_eq, j.commutes]; exact (low _).algebraMap_mem c
  | add _ _ h k => rw [map_add]; exact (low _).add_mem h k
  | mul_X _ i h => rw [map_mul]; exact (low _).mul_mem h (hx i)

/-- The deck involution cannot be made linear in any polynomial coordinates. -/
theorem nonlinear_deck {e : ℕ} (he : 3 ≤ e) : ¬ Cover.Linearizable (F e) :=
  fun h => noncoordinate he ((Cover.linearizable_iff (F_nonunit e)).mp h)

end Torus
