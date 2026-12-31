import GeneralDeltaIP.MosaicProject.Results
import GeneralDeltaIP.BlockSimple.Results
import GeneralDeltaIP.FocusCells.Results

/-! # Reduction of a cell with no supported words

A cell of order at most two in the absence of a supported word
has rank at most two. Remove a zero label or one of two labels
with identical readings *in the same cell*. This preserves the
absence of supported words in all cells.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

def Clear (U : Space E) (p : E → C) :=
  ∀ c x, x ∈ U → support x ⊆ fiber p c → x = 0

def Repeat (U : Space E) (p : E → C) (i : E) :=
  (∀ x ∈ U, x i = 0) ∨ ∃ j, i ≠ j ∧ p i = p j ∧ ∀ x ∈ U, x i = x j

theorem Clear.shrink (h : Clear U p) {i : E} (same : Repeat U p i) :
    Clear (project U {i}ᶜ) (p ∘ Subtype.val) := by
  rintro c _ ⟨x,hx,rfl⟩ sub
  have inside (j : E) (ne : j ≠ i) (nz : x j ≠ 0) : p j = c :=
    sub (show (⟨j,ne⟩ : ↥({i}ᶜ : Set E)) ∈ support (restrictCoords (ZMod 2) {i}ᶜ x) from nz)
  have zero : x = 0 := by
    apply h c x hx
    intro j hj
    by_cases hij : j = i
    · subst j
      rcases same with dead|⟨k,nk,pk,matchx⟩
      · exact (hj (dead _ hx)).elim
      exact pk.trans (inside k nk.symm (fun e ↦ hj ((matchx x hx).trans e)))
    exact inside j hij hj
  rw [zero,map_zero]

theorem simpleCells (h : ∀ i, ¬ Repeat U p i) (c : C) : Simple (project U (fiber p c)) := by
  refine ⟨?_,?_,fun i ↦ .inr ⟨i,Set.mem_univ _,fun _ _ ↦ rfl⟩⟩
  · intro i _
    by_contra! zero
    exact h i (.inl fun x hx ↦ zero _ (mem_project.mpr ⟨x,hx,rfl⟩))
  intro i _ j _ eq
  apply Subtype.ext
  by_contra ne
  exact h i (.inr ⟨j,ne,Eq.trans (show p i = c from i.property) (Eq.symm j.property),
    fun x hx ↦ eq _ (mem_project.mpr ⟨x,hx,rfl⟩)⟩)

end GroupOptimization.GeneralDeltaIP.Mosaic
