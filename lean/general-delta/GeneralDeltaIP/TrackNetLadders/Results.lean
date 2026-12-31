import GeneralDeltaChallenges.TrackNetLayers
import GeneralDeltaIP.TrackNetLeast.Results
import GeneralDeltaIP.TrackNetMenger.Results

/-! # Endpoint choices for a nested ladder of minimum separations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet Jump

variable {I J K L R C S T E F P Q V W : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

theorem ladders : Ladders := by
  intro V _ n b G p bound
  have find (i : ℕ) : ∃ A B, Split G (early p i) (late p i) A B ∧ (A ∩ B).ncard ≤ b ∧
      (i = 0 → A = ∅) ∧ (n < i → A = Set.univ) ∧
      (0 < i → i ≤ n → Least G (early p i) (late p i) A B) := by
    by_cases z : i = 0
    · subst i
      refine ⟨∅,Set.univ,⟨by simp,?_,Set.subset_univ _,?_⟩,by simp,fun _ ↦ rfl,?_,?_⟩
      · rintro _ ⟨x,_,lt⟩
        exact (Nat.not_lt_zero _ lt).elim
      · exact fun u _ hu ↦ (hu (Set.mem_univ u)).elim
      · omega
      · omega
    by_cases top : n < i
    · refine ⟨Set.univ,∅,⟨by simp,Set.subset_univ _,?_,?_⟩,by simp,?_,fun _ ↦ rfl,?_⟩
      · rintro _ ⟨x,_,le⟩
        omega
      · exact fun _ v _ hv ↦ (hv (Set.mem_univ v)).elim
      · exact fun eq ↦ (z eq).elim
      · omega
    obtain ⟨A,B,best⟩ := minimum G (early p i) (late p i)
    obtain ⟨C,D,cut,size⟩ := menger G _ _ b (bound i)
    exact ⟨A,B,best.toSplit,(best.best _ _ cut).trans size,fun eq ↦ (z eq).elim,
      fun lt ↦ (top lt).elim,fun _ _ ↦ best⟩
  choose A B cut size first last best using find
  refine ⟨A,B,cut,size,?_,first 0 rfl,last (n+1) (Nat.lt_succ_self _)⟩
  intro i j le
  by_cases z : i = 0
  · rw [first i z]
    exact Set.empty_subset _
  by_cases top : n < j
  · rw [last j top]
    exact Set.subset_univ _
  have up : early p i ⊆ early p j := by
    rintro x ⟨v,e,lt⟩
    exact ⟨v,e,lt.trans_le le⟩
  have down : late p j ⊆ late p i := by
    rintro x ⟨v,e,l⟩
    exact ⟨v,e,le.trans l⟩
  exact (nested G _ _ _ _ _ _ _ _ up down (best i (by omega) (by omega))
    (best j (by omega) (by omega))).1

end GroupOptimization.GeneralDeltaIP.TrackNet
