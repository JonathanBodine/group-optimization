import GeneralDeltaIP.Paper3.TutteChart

/-!
# Column deletion and row contraction in a binary chart
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Tutte

open Binary Relations Function Matrix
open Module (finrank)
open scoped Classical

variable {I J K : Type} {A T : Matrix I J ℤ} {B : Matrix I J (ZMod 2)}
    {a b x y : I} {e f c d : J}

variable [Fintype I]

theorem remove_row (B : Matrix I J (ZMod 2)) (x : I) :
    HasMinor (graph B) (graph (B.submatrix (rest x) id)) := by
  let v := Sum.map (rest x) (id : J → J)
  apply (Grid.readMinor _ _).mpr
  refine ⟨{.inl x},v,Sum.map_injective.mpr ⟨Subtype.val_injective,injective_id⟩,?_,
    le_antisymm ?_ ?_⟩
  · rintro (i|j)
    · simp [v,rest,i.property]
    simp [v]
  · intro y h
    obtain ⟨z,hz,pins,rfl⟩ := Grid.mem_pinRead.mp h
    apply mem_graph.mpr
    intro j
    change z (.inr j) = ∑ k : Away x, z (.inl k.val) * B k.val j
    rw [mem_graph.mp hz j,← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ≠ x)]
    have zero : (∑ i : {i // ¬ i ≠ x}, z (.inl i.val) * B i.val j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [show i.val = x from not_ne_iff.mp i.property,pins _ rfl,zero_mul]
    rw [zero,add_zero]
  apply graph_le
  intro i
  apply Grid.mem_pinRead.mpr
  refine ⟨word B i.val,word_mem _ _,?_,?_⟩
  · rintro _ rfl
    simp [word,Ne.symm i.property]
  funext t
  rcases t with a|j
  · simp [word,v,rest]
    rw [Subtype.val_inj]
  rfl

theorem remove_col (B : Matrix I J (ZMod 2)) (c : J) :
    HasMinor (graph B) (graph (B.submatrix id (rest c))) := by
  let v := Sum.map (id : I → I) (rest c)
  apply (Grid.readMinor _ _).mpr
  refine ⟨∅,v,Sum.map_injective.mpr ⟨injective_id,Subtype.val_injective⟩,
    fun _ ↦ Set.notMem_empty _,le_antisymm ?_ ?_⟩
  · intro y h
    obtain ⟨z,hz,_,rfl⟩ := Grid.mem_pinRead.mp h
    exact mem_graph.mpr fun j ↦ mem_graph.mp hz j.val
  apply graph_le
  intro i
  refine Grid.mem_pinRead.mpr ⟨word B i,word_mem _ _,by simp,?_⟩
  funext t
  rcases t with a|j <;> rfl

theorem card_away_lt (x : I) : Fintype.card (Away x) < Fintype.card I :=
  Fintype.card_subtype_lt (x := x) (by simp)

end Tutte

end GroupOptimization.GeneralDeltaIP.Paper.S3
