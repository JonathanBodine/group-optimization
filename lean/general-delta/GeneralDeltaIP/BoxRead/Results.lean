import GeneralDeltaIP.BoxExterior.Results
import GeneralDeltaIP.BoxShort.Results
import GeneralDeltaIP.BoxSeries.Results
import GeneralDeltaIP.BoxFace.Results
import GeneralDeltaIP.BoxCross.Results

/-! # Reading a subcubic graph in a grid of faces

Both diagonals may occur in a cell. After imposing zero on the
unselected ordinary labels, a diagonal has the same reading as
some selected edge or is identically zero.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication Interior

variable {E V I J : Type} {U W : Space E} {X : Space I}
    {P S : Set E} {n k m d r s : ℕ} {u v w : Vertex n}
    {l : Edge n → E} {a z : E → Vertex n} {f : I → Edge n}

theorem allCheap : AllCheap := by
  intro E I n m a z B f good lines sparse e
  by_cases h : B.between (a e) ∨ B.between (z e)
  · exact short f sparse _ _ (good e h)
  have quiet := exterior B f lines
  exact .inl fun x hx ↦ (quiet x hx _ (not_or.mp h).1).trans (quiet x hx _ (not_or.mp h).2).symm

theorem drawLocal : DrawLocal := by
  rintro E I _ _ n m a z B X ⟨l,inj,links⟩ good ⟨g,mono,thin,rfl⟩
  obtain ⟨ic,_,lines,_⟩ := crossings B
  have sub : Set.range (B.cross ∘ g) ⊆ Set.range B.cross := by
    rintro _ ⟨i,rfl⟩
    exact Set.mem_range_self _
  have ins : InteriorLines B (B.cross ∘ g) :=
    ⟨fun i j h ↦ lines.1 i j (sub h),fun i j h ↦ lines.2 i j (sub h)⟩
  have cheap := allCheap _ _ B _ good ins (sparsity B g thin)
  rw [← faceGrid B,copies_comp]
  exact cheapSeries a z l _ inj links (ic.comp mono) cheap

end GroupOptimization.GeneralDeltaIP.BoxGrid
