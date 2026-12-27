module

public import KorasRussell.RelativeCancellation.Homogeneous.Coprime
public import KorasRussell.RelativeCancellation.Homogeneous.Scaling

/-!
# The positive weights of the homogeneous pair

The cylinder variables are assigned weight one. The marked functions and
the middle coordinate are homogeneous, and uv has greater weight than S.
-/

@[expose] public section
noncomputable section

open MvPolynomial

namespace KorasRussell.Relative.Homogeneous

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {n : ℕ}

theorem point_ext {φ ψ : Cylinder k n →ₐ[k] R}
    (hx : φ (x k n) = ψ (x k n)) (hy : φ (y k n) = ψ (y k n))
    (hz : φ (z k n) = ψ (z k n)) (hl : ∀ i, φ (X i) = ψ (X i)) : φ = ψ := by
  apply MvPolynomial.algHom_ext' _ hl
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

theorem point_eq (φ : Cylinder k n →ₐ[k] R) :
    point (φ (x k n)) (φ (y k n)) (φ (z k n)) (fun i => φ (X i)) = φ :=
  point_ext (point_x _ _ _ _) (point_y _ _ _ _) (point_z _ _ _ _) (fun _ => point_X _ _ _ _ _)

def generators (k : Type*) [CommRing k] (n : ℕ) : Set (Cylinder k n) :=
  {x k n, y k n, z k n} ∪ Set.range X

theorem generated (k : Type*) [CommRing k] (n : ℕ) :
    Algebra.adjoin k (generators k n) = ⊤ := by
  let A := Algebra.adjoin k (generators k n)
  have hc (p : Model.Three k) : C p ∈ A := by
    induction p using MvPolynomial.induction_on with
    | C a => exact A.algebraMap_mem a
    | add f g hf hg => rw [map_add]; exact A.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul]
      apply A.mul_mem hf
      apply Algebra.subset_adjoin
      left
      fin_cases i <;> simp [x,y,z]
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact hc a
  | add p q hp hq => exact A.add_mem hp hq
  | mul_X p i hp => exact A.mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i,rfl⟩))

def wx (m : ℕ) := m + 1
def wz (m r : ℕ) := m*r - (m+1)
def wu (m r : ℕ) := m*r
def ws (m r : ℕ) := (m+1)*r
def wv (m r : ℕ) := (m+1)*(m*r-1)

theorem wx_wz {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) : wx m + wz m r = wu m r := by
  unfold wx wz wu
  apply Nat.add_sub_of_le
  nlinarith

theorem wx_wv {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) : wx m + wv m r = ws m r * m := by
  unfold wx wv ws
  rw [Nat.mul_sub, mul_one, Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega)))]
  ring

theorem positive_shift {m r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r) :
    ws m r < wu m r + wv m r := by
  have hh := wx_wv hm hr
  have h₀ : wx m < wu m r := by unfold wx wu; nlinarith
  have h₁ : ws m r ≤ ws m r * m := Nat.le_mul_of_pos_right _ (by omega)
  omega

section Scale
open Polynomial

def scaling (k : Type*) [CommRing k] (n m r : ℕ) : Scaling k (Cylinder k n) where
  map := point (Polynomial.X^(wx m) * Polynomial.C (x k n))
    (Polynomial.X^r * Polynomial.C (y k n))
    (Polynomial.X^(wz m r) * Polynomial.C (z k n))
    (fun i => Polynomial.X * Polynomial.C (MvPolynomial.X i))
  eval_one := by
    let e := (Polynomial.aeval (R := Cylinder k n) (1 : Cylinder k n)).restrictScalars k
    let φ := point (k := k) (Polynomial.X^(wx m) * Polynomial.C (x k n))
      (Polynomial.X^r * Polynomial.C (y k n))
      (Polynomial.X^(wz m r) * Polynomial.C (z k n))
      (fun i : Fin n => Polynomial.X * Polynomial.C (MvPolynomial.X i))
    have he : e.comp φ = AlgHom.id k _ := by
      apply point_ext <;> simp [e,φ]
    intro b
    change Polynomial.eval 1 (φ b) = b
    exact DFunLike.congr_fun he b

end Scale

variable (k : Type*) [CommRing k] (n m r : ℕ)

theorem pure_x : (scaling k n m r).Pure (x k n) (wx m) := point_x _ _ _ _
theorem pure_y : (scaling k n m r).Pure (y k n) r := point_y _ _ _ _
theorem pure_z : (scaling k n m r).Pure (z k n) (wz m r) := point_z _ _ _ _

theorem pure_X (i : Fin n) : (scaling k n m r).Pure (X i) 1 := by
  rw [Scaling.Pure, pow_one]
  exact point_X _ _ _ _ _

theorem scaled_graded : (scaling k n m r).Graded := by
  apply Scaling.graded_of_generators _ _ (generated k n)
  intro p hp
  simp only [generators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_range] at hp
  rcases hp with (rfl | rfl | rfl) | ⟨i,rfl⟩
  · exact ⟨_, pure_x _ _ _ _⟩
  · exact ⟨_, pure_y _ _ _ _⟩
  · exact ⟨_, pure_z _ _ _ _⟩
  · exact ⟨_, pure_X _ _ _ _ _⟩

theorem pure_U (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (scaling k n m r).Pure (U k n m) (wu m r) := by
  rw [U_eq, Model.first]
  have hxz := (pure_x k n m r).mul (pure_z k n m r)
  rw [wx_wz hm hr] at hxz
  exact hxz.sub (by simpa only [wu, mul_comm r m] using (pure_y k n m r).pow m)

theorem pure_S (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (scaling k n m r).Pure (S k n m r) (ws m r) := by
  apply ((pure_x k n m r).pow r).add
  simpa only [wu, wx, add_mul, one_mul] using (pure_U k n m r hm hr).mul (pure_y k n m r)

theorem pure_V (k : Type*) [Field k] (n m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (scaling k n m r).Pure (V k n m r) (wv m r) := by
  let ρ := scaling k n m r
  have hp : ρ.Pure (x k n * V k n m r) (wx m + wv m r) := by
    rw [relation k n m r (by omega), wx_wv hm hr]
    apply ((pure_S k n m r hm hr).pow m).add
    have hu := pure_U k n m r hm hr
    rw [show ws m r * m = wu m r + wu m r * m by unfold ws wu; ring]
    exact hu.mul (hu.pow m)
  have hn : x k n ≠ 0 := (map_ne_zero_iff _ (C_injective _ _)).mpr (X_ne_zero _)
  have hx : ρ.map (x k n) = Polynomial.X^(wx m) * Polynomial.C (x k n) :=
    pure_x k n m r
  unfold Scaling.Pure at *
  rw [map_mul, hx, pow_add, map_mul, mul_mul_mul_comm] at hp
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (wx m) Polynomial.X_ne_zero)
    (Polynomial.C_ne_zero.mpr hn))
  exact hp

theorem pure_speed (k : Type*) [Field k] (n m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (scaling k n m r).Pure (speed k n m r) (wu m r + wv m r) :=
  (pure_U k n m r hm hr).mul (pure_V k n m r hm hr)

end KorasRussell.Relative.Homogeneous
