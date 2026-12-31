import GeneralDeltaIP.InterpolationMinimal.Basic
import GeneralDeltaIP.InterpolationMove.Results
import GeneralDeltaIP.InterpolationSave.Results

/-! # The changed rows have bounded rank at a nearest failure -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem undoTest : UndoTest := undoTest_of_save saveWitness

theorem smallChange_of_undo (aug : AugmentEdit) (test : UndoTest) : SmallChange := by
  intro I J _ _ W Y D R k minimal v base
  have fail : ¬editRows (Y ∘ v) D k := by
    rintro ⟨F,rk,fit⟩
    apply minimal.fail
    intro w hw
    refine ⟨F,rk,?_⟩
    intro l hl
    have eq : w l = v l := by
      apply base.1.1.agree (hw.2 l hl).1 (base.2 l hl).1
      intro i hi
      rw [(hw.2 l hl).2 i hi,(base.2 l hl).2 i hi]
    rw [Function.comp_apply,eq]
    exact fit l hl
  obtain ⟨S,sd,ss,C,cs,bad⟩ := smallWitness _ _ k fail
  by_contra! big
  have ne : (D \ R).Nonempty := by
    by_contra empty
    rw [Set.not_nonempty_iff_eq_empty.mp empty] at big
    rw [rows, Set.image_empty, Submodule.span_empty, finrank_bot] at big
    exact Nat.not_lt_zero _ big
  have extra := aug W Y D R k minimal ne v base
  have restricted := (costFull _ _ _).mp (((costFull _ _ _).mpr extra).restrict
    (show D \ R ⊆ D from Set.sdiff_subset))
  obtain ⟨X,hx,large,u,p,prep⟩ := prepare _ (D \ R) S C _ _ (k+1) (steps k)
    ss cs restricted big
  exact bad (test W Y D R k v minimal base S sd C X u p hx large prep)

theorem smallChange : SmallChange := smallChange_of_undo augmentEdit undoTest

theorem betweenTables : BetweenTables := betweenTables_of_bound smallChange

end GroupOptimization.GeneralDeltaIP.Interpolation
