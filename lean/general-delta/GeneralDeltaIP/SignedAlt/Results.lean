import GeneralDeltaChallenges.SignedAlternative
import GeneralDeltaIP.SignedSnap.Results
import GeneralDeltaIP.SignedClear.Results

/-! # The signed clique alternative with a prescribed set of roots -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed

open Finset Function
open scoped Classical

theorem alternative : Alternative := by
  intro V I _ _ G C r k root enough
  rcases packing G (Set.range r) (4*k) with pack|⟨H,cost,hit⟩
  · obtain ⟨S,F,odd,apart,many,clear⟩ := clearBranches G C r (4*k) root.toModel root.root pack
    exact .inl (clearToExtra G C r k root S F odd apart (by omega) clear)
  right
  have quiet (S) (sub : S ⊆ Hᶜ) : ¬ Odd G (Set.range r ∩ Hᶜ) S := by
    rintro ⟨x,hx,y,hy,path⟩
    exact hit S ⟨x,hx.1,y,hy.1,path⟩ (Set.disjoint_left.mpr fun _ h ↦ sub h)
  obtain ⟨B,bd,p,col,clos,bal⟩ := balancedPart G Hᶜ _ Set.inter_subset_right quiet
  exact ⟨H,by omega,B,bd,p,clos,bal,fun i avoid ↦ col.1 ⟨⟨i,rfl⟩,avoid⟩⟩

end GroupOptimization.GeneralDeltaIP.Signed
