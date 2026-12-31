import GeneralDeltaChallenges.StarRepair
import GeneralDeltaIP.TraceLocal.Relabel
import GeneralDeltaIP.Replication.Spectrum

/-! # Deleting supports until all remaining local sections are clean -/

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Binary Replication Cap Saturation
open scoped Classical

private def labels {E V : Type} (Y : V → Set E) (T : Finset V) (v : V) :
    ↥((localSet Y T v)ᶜ) ≃ domain Y (insert v T) where
  toFun x := ⟨x.val.val, by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact x.property
    exact x.val.property w h⟩
  invFun y := ⟨⟨y.val,fun w hw ↦ y.property w (Finset.mem_insert_of_mem hw)⟩,
    y.property v (Finset.mem_insert_self _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem reread {K E V : Type} [Field K] (Y : V → Set E) (T : Finset V)
    (v : V) (U : Submodule K (E → K)) :
    project (project U (domain Y T)) (localSet Y T v)ᶜ =
      copies (project U (domain Y (insert v T))) (labels Y T v) := by
  rw [project,project,project,copies,← Submodule.map_comp,← Submodule.map_comp]
  rfl

theorem reindex : Reindex := by
  intro E V _ Y T v L W
  dsimp only
  rw [reread Y T v L,reread Y T v W,rho_copies (labels Y T v).surjective,
    modTwo_copies (labels Y T v).surjective,codimSum_equiv]
  exact ⟨rfl,rfl⟩

/-- Minimize the remaining weight subject to the joint deletion budget. -/
theorem filter_of (cost : Spending) (step : Improve) : Filter := by
  intro E V _ _ D k L W cap near Y B
  let c := budget D k
  let remaining (T : Finset V) := weight (project L (domain Y T)) (project W (domain Y T)) c
  let choices := {T : Finset V | Disjoint T B ∧ T.card + remaining T ≤ D*c}
  have start : ∅ ∈ choices := by
    refine ⟨by simp,?_⟩
    rw [Finset.card_empty,zero_add]
    exact (cost L W cap near (domain Y ∅)).2.le
  obtain ⟨T,⟨dis,bound⟩,least⟩ := Set.exists_min_image choices remaining choices.toFinite ⟨∅,start⟩
  refine ⟨T,dis,(Nat.le_add_right _ _).trans bound,?_⟩
  intro v out
  by_contra dirty
  obtain ⟨hv,ht⟩ := not_or.mp (mt Finset.mem_union.mpr out)
  obtain ⟨rho_eq,loss_eq⟩ := reindex Y T v L W
  have small := (cost L W cap near (domain Y (insert v T))).1
  rw [← loss_eq] at small
  have less : remaining (insert v T) < remaining T := by
    have drop := step _ _ _ small dirty
    unfold weight at drop
    rw [rho_eq,loss_eq] at drop
    exact drop
  apply less.not_ge
  apply least
  refine ⟨Finset.disjoint_insert_left.mpr ⟨hv,dis⟩,?_⟩
  rw [Finset.card_insert_of_notMem ht]
  omega

end GroupOptimization.GeneralDeltaIP.StarRepair
