import GeneralDeltaIP.TableIntervals.Results
import GeneralDeltaIP.TableWords.Results

/-! # A nested minimum-cut interval gives independent middle blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

theorem middleClosed : MiddleClosed := by
  intro E I _ U m s A D R h i x hx
  have inside : R i ⊆ D \ A := h.all ▸ Set.subset_iUnion R i
  obtain ⟨_,_,c,hc,same⟩ := (middleWords U A D h.base x).mp hx
  have add := intervals U A D (R i) m h.base inside h.order h.top (h.tight i).1 (h.tight i).2
  obtain ⟨y,hy,eq⟩ := parts (center U A) _ _ inside add c hc
  refine (middleWords U A D h.base _).mpr ⟨⟨0,U.zero_mem,?_⟩,⟨0,U.zero_mem,?_⟩,y,hy,?_⟩
  · exact fun _ hi ↦ Set.indicator_of_notMem (fun h ↦ (inside h).2 hi) _
  · exact fun _ hi ↦ Set.indicator_of_notMem (fun h ↦ hi (inside h).1) _
  intro j hj
  rw [← eq hj]
  by_cases hit : j ∈ R i
  · rw [Set.indicator_of_mem hit,Set.indicator_of_mem hit,same hj]
  rw [Set.indicator_of_notMem hit,Set.indicator_of_notMem hit]

end GroupOptimization.GeneralDeltaIP.TableCut
