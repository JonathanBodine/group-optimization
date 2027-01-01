import GeneralDeltaIP.Paper6.AritySearch

/-! # Coarsening a partition and the strict descent bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Finset Matrix Module Binary Function Block
open S2.PivotSearch
open scoped Classical

variable {E : Type} {U : Rows E} {K D : Set E} {p q : E → E}
  {b : Bool} {x : E}

def merge (p : E → E) (D : Set E) (x : E) (i : E) :=
  if i ∈ D then p x else p i

namespace Move

variable (h : Move U K b q p D x)
include h

theorem join {i j} (eq : p i = p j) : merge p D x i = merge p D x j := by
  have iff : i ∈ D ↔ j ∈ D := ⟨h.whole eq,h.whole eq.symm⟩
  simp only [merge,iff,eq]

theorem newPart (j : E) :
    fiber (merge p D x) j = D ∨ fiber (merge p D x) j = fiber p j ∨
      fiber (merge p D x) j = ∅ := by
  by_cases eq : p x = j
  · left
    ext i
    change merge p D x i = j ↔ _
    rw [merge]
    split
    · exact iff_of_true eq (by assumption)
    next miss => exact iff_of_false (fun e ↦ miss (h.whole (eq.trans e.symm) h.hit)) miss
  right
  by_cases any : ∃ k ∈ D, p k = j
  · obtain ⟨k,hk,kj⟩ := any
    right
    ext i
    change merge p D x i = j ↔ i ∈ (∅ : Set E)
    rw [iff_false_intro (Set.notMem_empty i),iff_false,merge]
    split
    · exact eq
    next miss => exact fun ij ↦ miss (h.whole (kj.trans ij.symm) hk)
  left
  ext i
  change merge p D x i = j ↔ p i = j
  rw [merge]
  split
  · next inside => exact iff_of_false eq (fun ij ↦ any ⟨i,inside,ij⟩)
  rfl

theorem preserves {P : Set E → Prop}
    (old : ∀ j, P (fiber p j)) (empty : P ∅) (fresh : P D) (j : E) :
    P (fiber (merge p D x) j) := by
  rcases h.newPart j with e | e | e
  · exact e.symm ▸ fresh
  · exact e.symm ▸ old j
  exact e.symm ▸ empty

def size [Fintype E] (p : E → E) := (univ.image p).card

theorem decrease [Fintype E] : size (merge p D x) < size p := by
  apply card_lt_card
  constructor
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    rw [merge]
    split
    · exact mem_image_of_mem _ (mem_univ x)
    exact mem_image_of_mem _ (mem_univ i)
  intro le
  obtain ⟨y,hy,diff⟩ := h.other
  obtain ⟨i,_,eq⟩ := mem_image.mp (le (mem_image_of_mem p (mem_univ y)))
  rw [merge] at eq
  split at eq
  · exact diff eq
  next miss => exact miss (h.whole eq.symm hy)

end Move

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
