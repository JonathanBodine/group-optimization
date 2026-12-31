import GeneralDeltaIP.SideCount.Results
import GeneralDeltaIP.TimeExceptions.Results

/-! # One sign retains half the contacts away from zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tracks

open Finset Matrix Module Cap
open scoped Classical

open DirectedPaths LinkageWall FenceClosure

variable {I V : Type} {f : I → Dart V} {D G H : Digraph (State V)}
  {x y : State V} {S : Finset (State V)} {R : Finset V} {u : State V → ℤ}
  {n r m b c z K : ℕ} {P : Linkage D m} {Q : Linkage D r}

def jumps (Q : Linkage D r) (u : State V → ℤ) :=
  univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ tin u x < tout u x

def exceptional (P : Linkage D m) (Q : Linkage D r) (u : State V → ℤ) :=
  univ.filter fun j ↦ ∃ x ∈ (Q.paths j).verts,
    tin u x ≤ 0 ∧ 0 ≤ tout u x ∧ (tin u x < tout u x ∨ P.UsesVertex x)

def quiet (Q : Linkage D r) (u : State V → ℤ) := univ \ jumps Q u

def selectQuiet (Q : Linkage D r) (u : State V → ℤ) :=
  pick Q ((quiet Q u).orderEmbOfFin rfl).toEmbedding

theorem clean_quiet (Q : Linkage D r) (u : State V → ℤ) :
    Clean (selectQuiet Q u) u := by
  rintro x ⟨i,mx⟩ lo hi jump
  have ok := (quiet Q u).orderEmbOfFin_mem rfl i
  exact (mem_sdiff.mp ok).2 (mem_filter.mpr ⟨mem_univ _,x,mx,lo,hi,jump⟩)

private theorem half {U : Type} {D : Digraph U} {P : Linkage D m} {Q : Linkage D r}
    {j : Fin r} (hit : j ∈ heavy P Q (2*z)) (B : Bool → Set U)
    (either : ∀ i, ∀ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts → x ∈ B true ∨ x ∈ B false) :
    j ∈ sideHits P Q z (B true) ∪ sideHits P Q z (B false) := by
  let A (d : Bool) := univ.filter fun i ↦
    ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts ∧ x ∈ B d
  have size : 2*z ≤ (A true ∪ A false).card := by
    refine (mem_filter.mp hit).2.trans (card_le_card ?_)
    intro i hi
    obtain ⟨x,hx,hq⟩ := (mem_filter.mp hi).2
    rcases either i x hx hq with h | e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,x,hx,hq,h⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,x,hx,hq,e⟩)
  have := card_union_le (A true) (A false)
  by_cases h : z ≤ (A true).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,show z ≤ (A false).card by omega⟩)

theorem either_side {j : Fin r} (hit : j ∈ heavy P Q (2*z))
    (clear : j ∉ exceptional P Q u) :
    j ∈ sideHits P Q z (side u true) ∪ sideHits P Q z (side u false) := by
  apply half hit (side u)
  intro i x hx hq
  change 0 < tin u x ∨ tout u x < 0
  by_contra! bad
  exact clear (mem_filter.mpr ⟨mem_univ _,x,hq,bad.1,bad.2,Or.inr ⟨i,hx⟩⟩)

end GroupOptimization.GeneralDeltaIP.Flow.Tracks
