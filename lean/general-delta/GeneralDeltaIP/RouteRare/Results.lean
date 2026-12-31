import GeneralDeltaIP.RouteRare.Outside

/-! # A maximal collection of rare terminal types -/

namespace GroupOptimization.GeneralDeltaIP.Routing

open Signed
open scoped Classical

theorem budget_mono (d : ℕ) : Monotone (budget d) := by
  apply monotone_nat_of_le_succ
  intro n
  change budget d n ≤ 5*budget d n + 5*d + 5
  omega

theorem rare : Rare := by
  intro V I K _ _ _ G C M d full few large
  let family := {S : Set K | Low G C (marks M S) (budget d S.ncard)}
  have empty : ∅ ∈ family := by
    have small : (∅ : Set V).ncard < Fintype.card I := by
      rw [Set.ncard_empty]
      omega
    change Low G C (marks M ∅) (budget d (∅ : Set K).ncard)
    simpa [marks,budget] using selfLow full small
  obtain ⟨S,low,best⟩ := Set.exists_max_image family Set.ncard family.toFinite ⟨∅,empty⟩
  have bound (U : Set K) : budget d U.ncard ≤ budget d d := by
    apply budget_mono
    have card := Set.ncard_le_ncard (Set.subset_univ U)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at card
    exact card.trans few
  refine ⟨Sᶜ,budget d S.ncard,bound S,by rw [compl_compl]; exact low,?_⟩
  intro k hk next
  have step : budget d (insert k S).ncard =
      budget d S.ncard + (4*budget d S.ncard + 5*d + 5) := by
    rw [Set.ncard_insert_of_notMem hk,budget]
    omega
  have room := (bound (insert k S)).trans_lt large
  rw [step] at room
  have add : insert k S ∈ family := by
    have un : marks M (insert k S) = marks M S ∪ M k := by
      rw [marks,Set.biUnion_insert,Set.union_comm]
      rfl
    change Low G C (marks M (insert k S)) (budget d (insert k S).ncard)
    rw [un,step]
    exact lowUnion G C _ _ _ _ full low next room
  have contra := best _ add
  rw [Set.ncard_insert_of_notMem hk] at contra
  omega

end GroupOptimization.GeneralDeltaIP.Routing
