import GeneralDeltaIP.FlowTrail.Extract
import GeneralDeltaIP.FlowTrail.Marks

/-! # Partitioning a thin circulation into short lists of lifted cycles -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Trail

open Finset Matrix
open scoped Classical

open GainGraphs

variable {V I G : Type} {f : I → Dart V} {γ : I → G} {S T : Finset I}
  {x y : State V}

theorem cycleBound : CycleBound := by
  intro V I G _ _ f γ S h fl
  suffices ∃ L : List (SimpleCycle (gainLift f γ)),
      L.length < (marks (Values f) γ S).card ∧
      ∀ w : I → ℤ, ((L.flatMap fun C ↦ C.arcs).map fun e ↦ w e.1).sum = ∑ i ∈ S, w i by
    obtain ⟨L,lt,e⟩ := this
    exact ⟨L,lt.trans_le (card_le_univ _),e⟩
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨[],marks_pos _ _ _,fun _ ↦ by simp⟩
    obtain ⟨C,nd,sub,zero⟩ := simplePart f γ S ne fl
    let T := (C.arcs.map Prod.fst).toFinset
    have smaller : S \ T ⊂ S := by
      refine ⟨sdiff_subset,fun bad ↦ ?_⟩
      obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil C.arcs C.nonempty
      have hT : j.1 ∈ T := List.mem_toFinset.mpr (List.mem_map_of_mem hj)
      exact (mem_sdiff.mp (bad (sub hT))).2 hT
    have eq : ∑ i ∈ S \ T, Values f i = 0 := by
      rw [sum_sdiff_eq_sub sub,fl,zero,sub_zero]
    obtain ⟨L,le,w⟩ := ih _ smaller (h.hereditary sdiff_subset) eq
    refine ⟨C::L,?_,fun p ↦ ?_⟩
    · have := h.strict fl smaller
      rw [List.length_cons]
      omega
    rw [List.flatMap_cons,List.map_append,List.sum_append,w,sum_sdiff_eq_sub sub,
      List.sum_toFinset _ nd,List.map_map]
    simp [Function.comp_def]

end GroupOptimization.GeneralDeltaIP.Flow.Trail
