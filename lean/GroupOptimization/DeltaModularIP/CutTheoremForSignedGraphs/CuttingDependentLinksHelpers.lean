import GroupOptimization.DeltaModularIP.CutTheoremForSignedGraphs.Definitions
import GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

noncomputable section

namespace GroupOptimization.DeltaModularIP.Cut

open Matrix Module
open scoped Classical

variable {V E R G I J K : Type}

/-! ## Statements -/

open PortGraph
open DirectedPaths
open Shared.Flow
open private extendDerivation from GroupOptimization.EP.CharacterCut
open private GainGraphs.independent_column_selection from GroupOptimization.EP.CharacterCut

section

open Finset
open Equality (Dom Access Cuts topDom)
open private Equality.walk_of from GroupOptimization.DeltaModularIP.Shared.Flow.EqualityFence

theorem cuttingDependentLinks_aux_free [Field K] (W : Submodule K (I → K)) (x y : I → K)
    (h : Equality.Independent W x y) : LinearIndependent K ![W.mkQ x,W.mkQ y] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b m
  rw [← map_smul,← map_smul,← map_add] at m
  exact h a b ((Submodule.Quotient.mk_eq_zero W).mp m)

variable [Fintype V] [Fintype E] [Fintype R] [AddCommGroup G] [Fintype G]
    (H : PortGraph V E R G)

theorem cuttingDependentLinks_aux_greedy [Fintype I] (q d : ℕ) (F : I → Finset I)
    (small : ∀ A : Finset I, A.Nonempty →
      ∃ i ∈ A, ∃ B : Finset I, B.card ≤ d ∧ i ∈ B ∧
        ∀ j ∈ A, j ∉ B → j ∉ F i ∧ i ∉ F j)
    (big : q * d < Fintype.card I) :
    ∃ e : Fin (q+1) ↪ I, Pairwise fun i j ↦ e j ∉ F (e i) := by
  have choose (n : ℕ) (A : Finset I) (size : n * d < A.card) :
      ∃ S ⊆ A, S.card = n+1 ∧ ∀ i ∈ S, ∀ j ∈ S, i ≠ j → j ∉ F i := by
    induction n generalizing A with
    | zero =>
      obtain ⟨x,hx⟩ := card_pos.mp (by simpa using size)
      exact ⟨{x},singleton_subset_iff.mpr hx,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨i,hi,B,hB,ib,good⟩ := small A (card_pos.mp (by omega))
      have le : n*d < (A \ B).card := by
        rw [Nat.succ_mul] at size
        have := card_sdiff_add_card_inter A B
        have := card_le_card (inter_subset_right (s₁ := A) (s₂ := B))
        omega
      obtain ⟨S,sub,c,h⟩ := ih _ le
      have out : i ∉ S := fun m ↦ (mem_sdiff.mp (sub m)).2 ib
      refine ⟨insert i S,insert_subset hi (sub.trans sdiff_subset),by simp [out,c],?_⟩
      intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|mx
      · obtain ⟨a,b⟩ := mem_sdiff.mp (sub ((mem_insert.mp hy).resolve_left ne.symm))
        exact (good _ a b).1
      rcases mem_insert.mp hy with rfl|my
      · obtain ⟨a,b⟩ := mem_sdiff.mp (sub mx)
        exact (good _ a b).2
      exact h _ mx _ my ne
  obtain ⟨S,_,sz,h⟩ := choose q univ (by simpa)
  let e := (S.equivFinOfCardEq sz).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i j ne ↦
    h _ (e i).property _ (e j).property (fun t ↦ ne (e.injective (Subtype.ext t)))⟩

end
end GroupOptimization.DeltaModularIP.Cut
end
