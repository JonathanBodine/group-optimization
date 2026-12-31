import GeneralDeltaChallenges.TrackLists
import GeneralDeltaIP.TrackCells.Results
import GeneralDeltaIP.TrackAlign.Results
import GeneralDeltaIP.TrackScore.Results

/-! # Simultaneously ordering the rows of a chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

private theorem aligned_int {n : ℕ} (x y : I → Fin n) (D : Set I) (ok : aligned x y D) :
    aligned (fun i ↦ ((x i).val : ℤ)) (fun i ↦ ((y i).val : ℤ)) D := by
  rcases ok with inc|dec
  · left
    intro i hi j hj le
    exact Int.ofNat_le.mpr (inc i hi j hj (Int.ofNat_lt.mp le))
  right
  intro i hi j hj le
  exact Int.ofNat_le.mpr (dec i hi j hj (Int.ofNat_lt.mp le))

theorem splitScores : SplitScores := by
  intro h
  obtain ⟨k,cut⟩ := align h
  refine ⟨k,?_⟩
  intro R C S T I _ _ _ _ rows cols A p good inj group x a b
  by_cases eq : a = b
  · subst b
    exact ⟨fun _ ↦ ⟨0,by positivity⟩,fun _ ↦ Or.inl (fun _ _ _ _ lt ↦ lt.le)⟩
  have dis : Disjoint (columnClass A a) (columnClass A b) :=
    Set.disjoint_left.mpr (fun j ha hb ↦ eq (Eq.trans (Eq.symm ha) hb))
  obtain ⟨U,V,small,withCuts⟩ := cut rows cols A p _ _ _ _ _ _ good inj dis
    (scoreAxis A a p good group) (scoreAxis A b p good group)
  obtain ⟨c,hc⟩ := separate U V k small
  let code := fun i ↦ c (score A a (p i)) (score A b (p i))
  refine ⟨code,fun l ↦ aligned_int _ _ _ (withCuts _ ?_)⟩
  intro i hi j hj
  exact hc _ _ _ _ ((show code i = l from hi).trans (Eq.symm hj))

theorem tracks_of_classes (classes : RowClasses) : Tracks := by
  intro h
  obtain ⟨k,all⟩ := classes h
  refine ⟨k,?_⟩
  intro R C S T _ _ _ _ rows cols A good
  obtain ⟨c,pieces⟩ := all rows cols A good
  choose f one sorted using fun j ↦ arrange _ _ (pieces j).2
  refine ⟨c,fun i ↦ f (c i) i,?_⟩
  intro j
  constructor
  · intro u hu v hv eq
    apply one j
    change c u = j at hu
    change c v = j at hv
    simpa only [hu,hv] using eq
  intro l
  obtain ⟨u,step⟩ := line A (cell c j) (f j) good (one j) (pieces j).1 (sorted j) l
  refine ⟨u,?_⟩
  intro x hx y hy le
  apply step x hx y hy
  change c x = j at hx
  change c y = j at hy
  simpa only [hx,hy] using le

end GroupOptimization.GeneralDeltaIP.Track
