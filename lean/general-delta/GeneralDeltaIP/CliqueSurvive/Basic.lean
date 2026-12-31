import GeneralDeltaChallenges.CliqueRainbow
import GeneralDeltaIP.MarkLayout.Cost
import GeneralDeltaIP.GridBase.Basic
import GeneralDeltaIP.GridPoints.Basic
import GeneralDeltaIP.Replication.Read

/-! # Selecting independent vertex potentials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ} {s : ℕ} {q : Edge n → E}

open Replication

theorem onEdges_injective (a : Fin s ↪o Fin n) : Injective (onEdges a) := by
  intro i j eq
  exact Subtype.ext (Prod.ext (a.injective (congrArg (fun v ↦ v.val.1) eq))
    (a.injective (congrArg (fun v ↦ v.val.2) eq)))

theorem selectCoords (V : Space (Fin n)) (size : s ≤ finrank (ZMod 2) V) :
    ∃ a : Fin s ↪o Fin n, ∀ y : Bits (Fin s), ∃ x ∈ V, ∀ i, x (a i) = y i := by
  obtain ⟨B,_,rank,ind⟩ := Grid.Maximum.basis V ∅ Set.univ
  rw [Set.empty_union,Set.empty_union,Grid.rank_univ] at rank
  rw [Set.empty_union,Grid.rank_empty,zero_add] at ind
  have top : project V B = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact ind
  have many : s ≤ B.ncard := size.trans_eq (rank.symm.trans ind)
  obtain ⟨T,sub,card⟩ := Set.exists_subset_card_eq many
  have h : T.toFinset.card = s := by
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
  let a := T.toFinset.orderEmbOfFin h
  refine ⟨a,?_⟩
  intro y
  let u := extend a y 0
  obtain ⟨x,hx,same⟩ := mem_project.mp (top.ge
    (show (fun i : B ↦ u i.val) ∈ (⊤ : Space B) from Submodule.mem_top))
  refine ⟨x,hx,fun i ↦ ?_⟩
  have mem : a i ∈ B := sub (Set.mem_toFinset.mp (T.toFinset.orderEmbOfFin_mem h i))
  exact (congrFun same ⟨a i,mem⟩).trans (a.injective.extend_apply y 0 i)

theorem Specified.restrict_of_potentials (spec : Specified U q P) (sub : W ≤ U)
    (a : Fin s ↪o Fin n)
    (pot : ∀ y : Bits (Fin s), ∃ x ∈ (copies (center W P) q).comap (difference n),
      ∀ i, x (a i) = y i) : Specified W (q ∘ onEdges a) P := by
  refine ⟨spec.1.comp (onEdges_injective a),spec.2.1.mono_left (Set.range_comp_subset_range _ _),?_⟩
  rw [← copies_comp]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    have mem : x ∈ gradient n := spec.2.2.le (Submodule.map_mono
      (show center W P ≤ center U P from inf_le_inf sub le_rfl) hx)
    obtain ⟨z,rfl⟩ := mem
    exact ⟨z ∘ a,rfl⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,hx,val⟩ := pot y
  refine ⟨difference n x,hx,?_⟩
  funext e
  change x (a e.val.1) - x (a e.val.2) = _
  rw [val,val]
  rfl

end GroupOptimization.GeneralDeltaIP.Clique
