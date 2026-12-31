import GeneralDeltaChallenges.ActualCode
import GeneralDeltaIP.ActualRepair.Results

/-! # Soundness of the computed grounded selection -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix Module Binary Gain.Reading

private theorem rank_covered {I : Type} [Fintype I]
    (U W D : Submodule (ZMod 2) (I → ZMod 2)) (covered : U ≤ W ⊔ D) :
    finrank (ZMod 2) U ≤ finrank (ZMod 2) W + finrank (ZMod 2) D := by
  exact (Submodule.finrank_mono covered).trans ((Nat.le_add_right _ _).trans_eq
    (Submodule.finrank_sup_add_finrank_inf_eq W D))

theorem chosenKeeps : ChosenKeeps := by
  classical
  intro N m p A S s simple chosen
  have inj : Function.Injective (slots S) := (S.orderEmbOfFin rfl).injective
  have base : ∀ i, Simple (restrictTo A S i) := Core.simple_select simple inj
  obtain ⟨root,full⟩ := Core.selected _ base s chosen
  let W := readings (ZMod 2) (A.submatrix id (slots S ∘ s))
  have dim : finrank (ZMod 2) W = p := by
    change finrank (ZMod 2) (readings (ZMod 2) ((restrictTo A S).submatrix id s)) = p
    rw [readings,← Matrix.rank_eq_finrank_span_cols]
    exact readingRank (inverse _ (Core.simple_select base chosen.inj) root).1 (ZMod 2)
  have span : W = readings (ZMod 2) (restrictTo A S) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨s i,rfl⟩
    rw [dim,readings,← Matrix.rank_eq_finrank_span_cols]
    exact full
  let col := (A.map (Int.castRingHom (ZMod 2))).col
  let D := Submodule.span (ZMod 2) (col '' (↑S : Set (Fin m))ᶜ)
  have small : finrank (ZMod 2) D ≤ m - S.card := by
    refine (finrank_span_le_ncard _ (Set.toFinite _)).trans
      (le_trans Set.ncard_image_le ?_)
    rw [Set.ncard_compl,Nat.card_fin,Set.ncard_coe_finset]
  have ran : Set.range (slots S) = (S : Set (Fin m)) := S.range_orderEmbOfFin rfl
  have covered : readings (ZMod 2) A ≤ W ⊔ D := by
    rw [span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j ∈ S
    · obtain ⟨i,rfl⟩ := ran.ge hj
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i,rfl⟩)
    exact Submodule.mem_sup_right (Submodule.subset_span ⟨j,hj,rfl⟩)
  refine ⟨inj.comp chosen.inj,fun i ↦ S.orderEmbOfFin_mem rfl (s i),root,?_,?_⟩
  · exact (rank_covered _ _ _ covered).trans (Nat.add_le_add dim.le small)
  intro E
  have inc := Submodule.map_mono (f := restrictCoords (ZMod 2) E) covered
  rw [Submodule.map_sup] at inc
  exact (rank_covered _ _ _ inc).trans
    (Nat.add_le_add_left ((Submodule.finrank_map_le _ _).trans small) _)

theorem selectionSound : SelectionSound := by
  intro N m t d k p A L R simple near gap thinR s sel
  have small := violations A L R near thinR
  have inj := sel.1
  have root := sel.2.2.1
  have ok := Core.simple_select simple inj
  obtain ⟨defect,loss⟩ := preserve A _ s simple sel gap
  have cap := signedCap _ ok root (k := k + d*t) fun E ↦ by
    have := defect E
    omega
  refine ⟨ok,root,selected_relations sel.2.1,?_,cap,packing ok root cap⟩
  exact (distance_triangle L (readings ℚ A) _).trans (Nat.add_le_add near (loss.trans (by omega)))

end GroupOptimization.GeneralDeltaIP.Actual
