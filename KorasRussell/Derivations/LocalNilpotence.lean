module

public import KorasRussell.Derivations.Definitions

/-!
# Local nilpotence on a generating set

An explicit sum of two nilpotence bounds controls the product. No
characteristic assumption is needed.
-/

@[expose] public section

namespace KorasRussell.LND

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]
variable {D : Derivation k B B} {x y : B} {m n : ℕ}

theorem iterate_zero_of_le (h : D^[m] x = 0) (hle : m ≤ n) : D^[n] x = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, h, iterate_map_zero]

theorem iterate_mul_zero (hx : D^[m] x = 0) (hy : D^[n] y = 0) :
    D^[m + n] (x*y) = 0 := by
  induction m generalizing x y n with
  | zero =>
    rw [show x = 0 from hx, zero_mul, iterate_map_zero]
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      rw [show y = 0 from hy, mul_zero, iterate_map_zero]
    | succ n iy =>
      have hx' : D^[m] (D x) = 0 := by rwa [Function.iterate_succ_apply] at hx
      have hy' : D^[n] (D y) = 0 := by rwa [Function.iterate_succ_apply] at hy
      rw [Nat.add_succ, Function.iterate_succ_apply, D.leibniz,
        smul_eq_mul, smul_eq_mul, iterate_map_add, iy hy', zero_add, mul_comm,
        show m.succ + n = m + n.succ by omega]
      exact ih hx' hy

/-- It suffices to check local nilpotence separately on every generator. -/
theorem of_generators (D : Derivation k B B) (s : Set B)
    (hs : Algebra.adjoin k s = ⊤) (h : ∀ x ∈ s, ∃ n : ℕ, D^[n] x = 0) :
    LocallyNilpotent D := by
  intro x
  have hx : x ∈ Algebra.adjoin k s := hs.symm ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap a => exact ⟨1, D.map_algebraMap a⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m+n, ?_⟩
    rw [iterate_map_add, iterate_zero_of_le hm (by omega), iterate_zero_of_le hn (by omega), add_zero]
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    exact ⟨_, iterate_mul_zero hm hn⟩

end KorasRussell.LND
