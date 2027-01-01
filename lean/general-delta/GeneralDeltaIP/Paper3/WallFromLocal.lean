import GeneralDeltaChallenges.Paper3Localization
import GeneralDeltaChallenges.Paper3WallPatch
import GeneralDeltaIP.RationalWallOrient.Results

/-! # The square supplied by Theorem 3.19 satisfies the input to Theorem 3.21. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Replication Subdivision Wall Tracks Perimeter PortCut Patchwork
open PotentialTable TableRegion
open scoped Classical

theorem Localization.Parts.supports {F V H : Type} [Fintype H]
    {T : Relations.Rel F V} {q : F → H} (parts : Localization.Parts T q) :
    Supports T q := by
  intro j z hz
  obtain ⟨y,⟨mem,sum⟩,_⟩ := parts z hz
  refine ⟨_,(mem j).1,?_⟩
  funext f
  by_cases h : q f = j
  · rw [Set.indicator_of_mem (show f ∈ q ⁻¹' {j} from h)]
    change y j (.inl f) = z (.inl f)
    rw [← sum,Finset.sum_apply,Fintype.sum_eq_single j]
    exact fun i ne ↦ (mem i).2 _ (h ▸ ne.symm)
  rw [Set.indicator_of_notMem (show f ∉ q ⁻¹' {j} from h)]
  exact (mem j).2 f h

theorem Localization.Local.patch {F E : Type} [Fintype F] [Fintype E]
    {r a b : ℕ} {ε : ℚ} {D : Link r → ℕ} (U : Space E) (e : F ⊕ Steps D ≃ E)
    (loc : Localization.Local D (copies U e) a b ε) :
    ∃ n : ℕ, ε * r ≤ n ∧ LocalizedPatch U a b n := by
  obtain ⟨H,fin,T,q,_,o,x,y,n,faith,even,parts,_,dist,_,_,remote,_,long,room,
    window,_,patch,both⟩ := loc
  exact ⟨n,long,F,H,inferInstance,fin,r,x,y,D,e,T,q,o,room,
    fun h ↦ remote.2.2 (window h),faith,even,parts.supports,patch,dist,both.1⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
