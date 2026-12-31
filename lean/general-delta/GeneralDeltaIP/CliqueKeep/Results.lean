import GeneralDeltaChallenges.CliqueBranches
import GeneralDeltaIP.SignedClosed.Results
import GeneralDeltaIP.SignedIntact.Results

/-! # Choosing untouched branches in the common part -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Signed

theorem keepBranches : KeepBranches := by
  intro V _ n s G L D B full closed many
  let S := {i | (L i ∩ B).Nonempty}
  let X := {i | ¬ Disjoint (L i) Dᶜ}
  have good : s ≤ (S \ X).ncard := by
    have ub : X.ncard ≤ Dᶜ.ncard := touched L full.2.1 Dᶜ
    have cover : S ⊆ (S \ X) ∪ X := by
      intro i hi
      by_cases bad : i ∈ X
      · exact .inr bad
      exact .inl ⟨hi,bad⟩
    have size := (Set.ncard_le_ncard cover).trans (Set.ncard_union_le _ _)
    change s + Dᶜ.ncard ≤ S.ncard at many
    omega
  obtain ⟨T,sub,card⟩ := Set.exists_subset_card_eq good
  have h : T.toFinset.card = s := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
  let a := T.toFinset.orderEmbOfFin h
  have hit (i : Fin s) : a i ∈ S \ X :=
    sub (Set.mem_toFinset.mp (T.toFinset.orderEmbOfFin_mem h i))
  have safe (i : Fin s) : L (a i) ⊆ D := by
    intro x hx
    by_contra bad
    exact (hit i).2 (Set.not_disjoint_iff.mpr ⟨x,hx,bad⟩)
  have model : Full G (L ∘ a) :=
    ⟨fun i ↦ full.1 _,fun _ _ d ↦ full.2.1 (a.injective.ne d),fun i ↦ full.2.2.1 _,
      fun _ _ d ↦ full.2.2.2 _ _ (a.injective.ne d)⟩
  refine ⟨a,safe,closedModel G (L ∘ a) D _ model closed safe ?_⟩
  intro i
  obtain ⟨x,hx,mem⟩ := (hit i).1
  exact ⟨x,hx,mem,safe i hx⟩

end GroupOptimization.GeneralDeltaIP.Clique
