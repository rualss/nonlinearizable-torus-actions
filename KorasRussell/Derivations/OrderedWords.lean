module

public import KorasRussell.Derivations.Distribution

/-!
# Ordered differential operators

On an involutive rational distribution it suffices to test a linear relation
on the ordered powers of any generating frame. The proof uses the elementary
commutator identity. Every interchange produces only one shorter word.
-/

@[expose] public section
noncomputable section

namespace KorasRussell.LND

/-- An ordered word has one block of arbitrary length for each generator.
We list the generators from innermost to outermost. -/
inductive Blocks {α : Type*} : List α → List α → Prop
  | nil : Blocks [] []
  | cons {w u : List α} {a : α} (n : ℕ) (h : Blocks w u) :
      Blocks (a :: w) (u ++ List.replicate n a)

theorem Blocks.insert {α : Type*} {w u : List α} (h : Blocks w u) {a : α} (ha : a ∈ w) :
    ∃ v, Blocks w v ∧ (a :: u).Perm v := by
  induction h with
  | nil => simp at ha
  | @cons w u b n h ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · refine ⟨_, .cons (n+1) h, ?_⟩
      rw [List.replicate_succ]
      exact List.perm_middle.symm
    · obtain ⟨v, hv, hp⟩ := ih ha
      exact ⟨_, .cons n hv, hp.append_right _⟩

theorem Blocks.empty {α : Type*} (w : List α) : Blocks w [] := by
  induction w with
  | nil => exact .nil
  | cons a w ih => exact .cons 0 ih

theorem Blocks.sort {α : Type*} (w u : List α) (h : ∀ a ∈ u, a ∈ w) :
    ∃ v, Blocks w v ∧ u.Perm v := by
  induction u with
  | nil => exact ⟨[], .empty w, .nil⟩
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := List.forall_mem_cons.mp h
    obtain ⟨v, hv, hp⟩ := ih hu
    obtain ⟨s, hs, hq⟩ := hv.insert ha
    exact ⟨_, hs, (hp.cons a).trans hq⟩

variable {k B : Type*} [CommRing k] [CommRing B] [Algebra k B]

/-- Words act by composition, with the leftmost operator acting last. -/
def word (w : List (Derivation k B B)) : B →+ B :=
  w.foldr (fun V F => V.toLinearMap.toAddMonoidHom.comp F) (AddMonoidHom.id B)

@[simp] theorem word_nil (x : B) : word ([] : List (Derivation k B B)) x = x := rfl

@[simp] theorem word_cons (V : Derivation k B B) (w : List (Derivation k B B)) (x : B) :
    word (V :: w) x = V (word w x) := rfl

theorem word_append (w s : List (Derivation k B B)) (x : B) :
    word (w ++ s) x = word w (word s x) := by
  induction w with
  | nil => rfl
  | cons V w ih => rw [List.cons_append, word_cons, ih, word_cons]

theorem word_replicate (V : Derivation k B B) (n : ℕ) (x : B) :
    word (List.replicate n V) x = V^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, word_cons, ih, Function.iterate_succ_apply']

variable {ι : Type*} [Fintype ι]

/-- Pair a family of ring elements with coefficients after applying a word. -/
def moment (x c : ι → B) (w : List (Derivation k B B)) : B :=
  ∑ i, c i * word w (x i)

theorem moment_swap (x c : ι → B) (p w : List (Derivation k B B)) (U V : Derivation k B B) :
    moment x c (p ++ U :: V :: w) - moment x c (p ++ V :: U :: w) =
      moment x c (p ++ ⁅U, V⁆ :: w) := by
  simp only [moment, word_append, word_cons, Derivation.commutator_apply,
    map_sub, mul_sub, Finset.sum_sub_distrib]

variable {S : Set (Derivation k B B)} {x c : ι → B}

/-- Modulo shorter words, moments do not depend on order. -/
theorem moment_perm (hS : Involutive S) {n : ℕ}
    (h : ∀ w : List (Derivation k B B), w.length < n → (∀ V ∈ w, V ∈ S) → moment x c w = 0)
    {u v : List (Derivation k B B)} (hp : u.Perm v)
    (p : List (Derivation k B B)) (hn : (p ++ u).length = n)
    (hu : ∀ V ∈ p ++ u, V ∈ S) : moment x c (p ++ u) = moment x c (p ++ v) := by
  induction hp generalizing p with
  | nil => rfl
  | cons V hperm ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      ih (p ++ [V]) (by simpa only [List.append_assoc, List.singleton_append] using hn)
        (by simpa only [List.append_assoc, List.singleton_append] using hu)
  | swap U V w =>
    apply sub_eq_zero.mp
    rw [moment_swap]
    have hm := List.forall_mem_append.mp hu
    obtain ⟨hV, hU, hw⟩ := by
      simpa only [List.forall_mem_cons] using hm.2
    exact h _ (by simp only [List.length_append, List.length_cons] at *; omega)
      (List.forall_mem_append.mpr ⟨hm.1, List.forall_mem_cons.mpr ⟨hS _ hV _ hU, hw⟩⟩)
  | trans h₁ _ ih₁ ih₂ =>
    rw [ih₁ p hn hu]
    refine ih₂ p ((h₁.append_left p).length_eq.symm.trans hn) ?_
    exact fun V hV => hu V ((h₁.append_left p).mem_iff.mpr hV)

/-- The generating list, regarded as a set. -/
def letters (w : List (Derivation k B B)) : Set (Derivation k B B) := {V | V ∈ w}

/-- All words in a distribution annihilate this linear relation. -/
def WordRelation (S : Set (Derivation k B B)) (x c : ι → B) : Prop :=
  ∀ w : List (Derivation k B B), (∀ V ∈ w, V ∈ S) → moment x c w = 0

/-- It suffices to test a relation on the moments of a single ordered frame. -/
theorem wordRelation_of_ordered (w : List (Derivation k B B))
    (hS : Involutive (distribution (letters w)))
    (h : ∀ u, Blocks w u → moment x c u = 0) :
    WordRelation (distribution (letters w)) x c := by
  let S := distribution (letters w)
  have gen : ∀ V ∈ w, V ∈ S := fun _ hV => mem_distribution hV
  intro u
  generalize he : u.length = n
  induction n using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro hu
    have low (p : List (Derivation k B B)) (hlt : p.length < n) (hp : ∀ V ∈ p, V ∈ S) :
        moment x c p = 0 := ih _ hlt p rfl hp
    have reorder (p q : List (Derivation k B B)) (hperm : p.Perm q)
        (hp : p.length = n) (hs : ∀ V ∈ p, V ∈ S) : moment x c p = moment x c q :=
      moment_perm hS low hperm [] hp hs
    have expand (p q : List (Derivation k B B)) (hp : ∀ V ∈ p, V ∈ S)
        (hq : ∀ V ∈ q, V ∈ w) (hlen : (p ++ q).length = n) : moment x c (p ++ q) = 0 := by
      induction p generalizing q with
      | nil =>
        obtain ⟨v, hv, hperm⟩ := Blocks.sort w q hq
        exact (reorder q v hperm hlen (fun V hV => gen V (hq V hV))).trans (h _ hv)
      | cons V p ip =>
        obtain ⟨hV, hrest⟩ := List.forall_mem_cons.mp hp
        have htest : Vanishes (letters w) (word (p ++ q) ∘ x) c := by
          intro W hW
          have hperm : (W :: (p ++ q)).Perm (p ++ W :: q) := List.perm_middle.symm
          have hlen' : (W :: (p ++ q)).length = n := hlen
          have hmem : ∀ U ∈ W :: (p ++ q), U ∈ S :=
            List.forall_mem_cons.mpr ⟨gen W hW, List.forall_mem_append.mpr
              ⟨hrest, fun U hU => gen U (hq U hU)⟩⟩
          exact (reorder _ _ hperm hlen' hmem).trans
            (ip _ hrest (List.forall_mem_cons.mpr ⟨hW, hq⟩) (hperm.length_eq.symm.trans hlen'))
        exact htest.extend hV
    simpa only [List.append_nil] using
      expand u [] hu (by simp) (by rwa [List.append_nil])

end KorasRussell.LND
