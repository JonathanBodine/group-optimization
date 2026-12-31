import GeneralDeltaIP.RankError.Graph
import GeneralDeltaIP.RankError.Normalize
import GeneralDeltaIP.RankError.Distance

/-! # Comparing rank error with the best regular space, in either direction -/

namespace GroupOptimization.GeneralDeltaIP.RankError

open Binary Matrix

variable {r s : ℕ} (A : Matrix (Fin r) (Fin s) (ZMod 2))

theorem graph_bijective : Function.Bijective (fun x : graph A ↦ x.val ∘ Sum.inl) := by
  constructor
  · intro x y h
    have he := (mem_graph.mp x.property).trans
      ((congrArg (fun z ↦ z ᵥ* A) h).trans (mem_graph.mp y.property).symm)
    apply Subtype.ext
    funext i
    cases i with
    | inl j => exact congrFun h j
    | inr j => exact congrFun he j
  · intro x
    exact ⟨⟨Sum.elim x (x ᵥ* A),mem_graph.mpr rfl⟩,rfl⟩

theorem matrix_of_comparison (W : Submodule (ZMod 2) (Fin r ⊕ Fin s → ZMod 2))
    (hw : Regular W) :
    ∃ T : Matrix (Fin r) (Fin s) ℤ, T.IsTotallyUnimodular ∧ error A T ≤ codimSum (graph A) W := by
  obtain ⟨R,hr,hb,hd⟩ := exists_graph_le_cost (graph_bijective A) hw
  obtain ⟨T,hT,rfl⟩ := of_regular_graph hr hb
  exact ⟨T,hT,(distance_error A T).symm.trans_le hd⟩

theorem mu_le_regularCost : mu A ≤ regularCost (graph A) := by
  obtain ⟨W,hW,he⟩ := exists_min_cost (graph A)
  obtain ⟨T,hT,hd⟩ := matrix_of_comparison A W hW
  exact ((mu_le_error A hT).trans hd).trans_eq he

theorem comparison : Comparison := by
  intro r s A
  refine ⟨regularDistance_le_mu A,(mu_le_regularCost A).trans
    (regularCost_le_twice_regularDistance _),?_⟩
  intro W hW
  obtain ⟨T,hT,hd⟩ := matrix_of_comparison A W hW
  exact ⟨T,hT,hd.trans (codimSum_le_twice_distance _ _)⟩

end GroupOptimization.GeneralDeltaIP.RankError
