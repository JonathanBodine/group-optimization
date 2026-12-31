import GeneralDeltaIP.PartnersBound.Results
import GeneralDeltaIP.SegmentsLayout.Results

/-! # Reducing the matching alternative to a rule on finite paths -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Partners

open Finset Function Filter
open scoped Classical

open Relations Border Timed Sample Roles PairDual Signal Mates GroupOptimization.GeneralDeltaIP.Alignment
open GroupOptimization.GeneralDeltaIP.Cross

variable {I J K X Y R C S T V W : Type} {a b k m n r s t h d l : ℕ}

private theorem singleton (P : Road 0 (Fin h) (Fin h)) : HasPairs P 1 := by
  obtain ⟨f,inv,ne,_⟩ := completion (id : Label 0 → Label 0) (by decide)
  let M : Matching 0 := ⟨f,inv,ne⟩
  exact ⟨M,Set.ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _ ↦ Subsingleton.elim _ _),
    Set.ncard_le_one_iff_subsingleton.mpr (fun _ _ _ _ ↦ Subsingleton.elim _ _)⟩

theorem fromProposals : FromProposals := by
  intro cb localSingle propose h
  obtain ⟨k,layout⟩ := Segments.layouts h
  obtain ⟨f,rule⟩ := propose h k
  obtain ⟨M,correct⟩ := repair f rule
  have good : regular h k := by
    intro X A P obs
    exact localTests cb localSingle (outer P) (sampled obs).1
  obtain ⟨d,bound⟩ := commonBounds M correct good
  refine ⟨max d 1,?_⟩
  intro n P pathP validP
  cases n with
  | zero =>
    obtain ⟨N,few,small⟩ := singleton P
    exact ⟨N,few.trans (le_max_right _ _),small.trans (le_max_right _ _)⟩
  | succ n =>
    obtain ⟨L⟩ := layout P pathP validP
    let F : Frame h k := ⟨n+1,by omega,P,pathP,validP,L⟩
    exact ⟨M F,(bound F).1.trans (le_max_left _ _),(bound F).2.trans (le_max_left _ _)⟩

end GroupOptimization.GeneralDeltaIP.Partners
