module

public import GroupOptimization.Wall.Quotient
public import GroupOptimization.Elementary.Unrooted

/-!
# A single wall near all the surviving bramble members

Paper II, Theorem 7.2 and Lemma 7.3 with the same threshold.
-/

@[expose] public section

namespace GroupOptimization.Wall

open LinkageWall BrambleWall RootedWall Elementary Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {D : Digraph V}
  {q k s : ℕ} {ℬ : Finset (Finset V)}

def Near (W : WallSubdivision D q) (X C : Finset V) : Prop :=
  (univ.filter fun i ↦ ¬ ringVertices W i ⊆ (C : Set V)).card ≤ X.card

omit [Fintype V] [DecidableEq V] in
theorem near_iff (W : WallSubdivision D q) (X C : Finset V) :
    Near W X C ↔
    ∀ I : Finset (Fin q), X.card < I.card → ∃ i ∈ I, ringVertices W i ⊆ (C : Set V) := by
  unfold Near
  constructor
  · intro h I hi
    by_contra! hn
    exact hi.not_ge ((card_le_card (show I ⊆ _ from
      fun i hu ↦ mem_filter.mpr ⟨mem_univ _,hn i hu⟩)).trans h)
  · intro h
    by_contra! hn
    obtain ⟨i,hi,hs⟩ := h _ hn
    exact (mem_filter.mp hi).2 hs

theorem threshold :
    ∃ a : ℕ, Primrec (tower a) ∧ (∀ q, 0 < tower a q) ∧
      ∀ q, 2 ≤ q → Unrooted.{u} q (tower a q) :=
  Elementary.unrooted

end GroupOptimization.Wall
