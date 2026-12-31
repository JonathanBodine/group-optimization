import GeneralDeltaIP.CliqueDifference.Basic
import GeneralDeltaIP.CliqueAffine.Results
import GeneralDeltaIP.CliqueRepeated.Results
import GeneralDeltaIP.CliqueCount.Results

/-! # A uniform bound for points in even affine dependencies -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem pointBound : PointBound := by
  intro D hd
  obtain ⟨a,kill⟩ := spanning D hd
  obtain ⟨h,_,star⟩ := twoStar D hd
  obtain ⟨b,count⟩ := countPoints a h
  refine ⟨b,?_⟩
  intro M T ι _ _ _ _ _ L A p cap showing pts
  obtain ⟨S,size,pairs⟩ := kill L A cap showing pts.complete
  have minor : HasMinor (modTwo L) (modTwo L) :=
    ⟨ι,modTwo L,.refl,Equiv.refl _,Replication.copies_id _⟩
  exact count A p S pts size pairs (repeated _ _ _ h showing pts (star L cap _ minor))

theorem differenceBound : DifferenceBound := by
  intro D hd
  obtain ⟨b,bound⟩ := pointBound D hd
  refine ⟨b,?_⟩
  intro ι T _ _ _ L V q cap one sep eq
  cases isEmpty_or_nonempty T with
  | inl emp => exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp)
  | inr ne =>
    obtain ⟨M,_,_,A,p,showing,pts,same⟩ := presentPoints V one sep ne
    obtain ⟨K,le,red⟩ := copyLift L q
    rw [same]
    exact bound K A p (le.trans cap) (by rwa [red,eq]) pts

end GroupOptimization.GeneralDeltaIP.Clique
