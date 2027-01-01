import GeneralDeltaIP.AstraThree.Parts
import GeneralDeltaIP.Paper6.ArityReorder
import GeneralDeltaIP.Paper6.ArityDense

/-! # Theorem 11.3. The unnumbered panel is exactly the selected matrix. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Three

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary PortMinor Terminals Systems
open Paper.S6.Arity.Local Paper.S6.Arity.Local.Splice

variable {n : ℕ} (F : Frame n)

theorem col_mem (b j) : col F b j ∈ F.S b := (F.S b).orderEmbOfFin_mem rfl j

theorem numbered (h : Coupled F) : Bijective (pos F) := by
  constructor
  · rintro (⟨b,i⟩|v) (⟨c,j⟩|w) e
    · change col F b i = col F c j at e
      have eq := (h.partition (col F b i)).unique (col_mem F b i) (e.symm ▸ col_mem F c j)
      subst c
      rw [(col F b).injective e]
    · exact w.elim
    · exact v.elim
    · exact v.elim
  intro i
  obtain ⟨b,hb,_⟩ := h.partition i
  obtain ⟨j,rfl⟩ := (show i ∈ Set.range (col F b) by rw [col,range_orderEmbOfFin]; exact hb)
  exact ⟨.inl ⟨b,j⟩,rfl⟩

def numbering (h : Coupled F) := Equiv.ofBijective _ (numbered F h)

theorem read (h : Coupled F) :
    (panel F).matrix = (matrix F).submatrix (index F) (pos F) := by
  rw [panel,Dense.original]
  ext i j
  rcases j with ⟨b,l⟩|j
  · rcases i with i|⟨c,i⟩
    · simp only [Dense.matrix,fromBlocks_apply₁₁,of_apply,submatrix_apply,index,Sum.elim_inl,
        matrix_right]
      rfl
    simp only [Dense.matrix,fromBlocks_apply₂₁,privateRows,of_apply,submatrix_apply,
      index,Sum.elim_inr,matrix_left]
    by_cases e : c = b
    · subst c
      simp [Dense.panel,Panel.privatePart,block,Dense.raw,pos,overQ]
    have out : col F b l ∉ F.S c := fun w ↦ e ((h.partition _).unique w (col_mem F b l))
    simp [e,pos,overQ,zeros F h i out]
  exact j.elim

theorem chosen_full (h : Coupled F) :
    LinearIndependent ℚ ((matrix F).submatrix (index F) id).row := by
  change LinearIndependent ℚ ((matrix F).row ∘ index F)
  rw [← linearIndepOn_range_iff (injective_index F h),range_index F h]
  exact (Greedy.extend_spec _ _).2.1

theorem full_panel (h : Coupled F) : LinearIndependent ℚ (panel F).matrix.row := by
  rw [read F h]
  exact relabel_full ((matrix F).submatrix (index F) id) (numbering F h).symm (chosen_full F h)

theorem original_space (h : Coupled F) :
    Display.space ((panel F).matrix.submatrix id (numbering F h).symm) = F.space := by
  have eq : (panel F).matrix.submatrix id (numbering F h).symm =
      (matrix F).submatrix (index F) id := by
    rw [read F h]
    ext i j
    exact congrArg (matrix F (index F i)) ((numbering F h).apply_symm_apply j)
  rw [eq,← span_keep,Greedy.span,← range_index F h]
  change _ = Submodule.span ℚ ((matrix F).row '' Set.range (index F))
  rw [← Set.range_comp]; rfl

end GroupOptimization.GeneralDeltaIP.Astra.Three
