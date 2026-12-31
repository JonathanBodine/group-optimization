import GeneralDeltaChallenges.BorderPivot
import GeneralDeltaIP.RepairRows.Results
import GeneralDeltaIP.RepairTable.Results
import GeneralDeltaIP.RepairUnits.Results

/-! # The response depends only on the terminal parts of the surviving unit rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

theorem keepOutput : KeepOutput := by
  intro I _ U A D B P v frame detect lift
  choose! y mem eq using lift
  have free := frame.basis
  have unit (i) (hi : i ∈ B) : release (center U P) B i (y i) := by
    refine ⟨mem i hi,?_⟩
    intro j hj
    exact (eq i hi j (frame.terminals hj)).trans ((free.2 i (.inr hi)).2 j (.inr hj))
  have idn : IdentityRows (center U P) B y := by
    refine ⟨⟨?_,(onUnits _ _).mpr (fun i hi ↦ ⟨_,unit i hi⟩)⟩,unit⟩
    intro x hx zero
    obtain ⟨inU,pins⟩ := mem_cut.mp hx
    apply detect x inU
    rintro i (pin|base)
    · exact pins i pin
    exact zero i base
  have first := (rowsSection _ _ _ idn B Set.Subset.rfl).1
  rw [Set.sdiff_self,cut_empty] at first
  have second := (rowsSection _ _ _ free B Set.subset_union_right).1
  have diff : (D ∪ B) \ B = D := by
    rw [Set.union_sdiff_right]
    exact Set.Subset.antisymm Set.sdiff_subset (fun _ hd ↦
      ⟨hd,fun hb ↦ Set.disjoint_left.mp frame.away hd (frame.terminals hb)⟩)
  rw [diff] at second
  rw [response,response,← first,← second,project,project,map_rows,map_rows]
  unfold rows
  congr 1
  exact Set.image_congr (fun i hi ↦ funext fun j ↦ eq i hi j.val j.property)

theorem presentValid_of_exchange (read : Enter) (lift : Cancel) : PresentValid := by
  intro I _ U A D B v unique frame R C _ _ p q one inj bad
  let P := exchange D (Subtype.val ∘ p) (Subtype.val ∘ q)
  have eq : response U P A = response U D A :=
    keepOutput U A D B P v frame (read U A D B v p q frame one inj bad)
      (lift U A D B v p q frame one inj bad)
  have sub : P ⊆ Aᶜ := by
    rintro i (keep|⟨j,rfl⟩)
    · exact unique.1 keep.1
    exact fun ha ↦ (q j).property (.inr ha)
  have same := unique.2 P sub eq
  obtain ⟨i⟩ := bad.1
  have hi : (p i).val ∈ P := same.symm ▸ (p i).property
  rcases hi with stay | ⟨j,eq⟩
  · exact stay.2 ⟨i,rfl⟩
  apply (q j).property
  left
  change (q j).val = _ at eq
  rw [eq]
  exact (p i).property

end GroupOptimization.GeneralDeltaIP.Border
