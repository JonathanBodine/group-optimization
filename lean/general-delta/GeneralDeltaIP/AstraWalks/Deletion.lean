import GeneralDeltaChallenges.AstraWalksDeletion
import GeneralDeltaIP.Paper5.Spectrum
import GeneralDeltaIP.Paper5.Gains
import GroupOptimization.IP.Spectrum

namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset GeneralDeltaIP.Flow Flow.Equality GainGraphs PackingTransversals WallAccess
open scoped Classical

private theorem cycleSpan {V I G : Type} [AddCommGroup G]
    {D : GainMultidigraph V I G} {H : AddSubgroup G} (eq : packingGains D = H) :
    packingGains D = (AddSubgroup.closure (Set.range (fun A : SimpleCycle D ↦ A.gain)) : Set G) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨P,rfl⟩
    exact AddSubgroup.list_sum_mem _ (fun g hg ↦
      AddSubgroup.subset_closure (List.mem_map.mp hg |>.imp fun _ h ↦ h.2))
  rw [eq]
  apply (AddSubgroup.closure_le _).mpr
  rintro g ⟨A,rfl⟩
  change A.gain ∈ (H : Set G)
  rw [← eq]
  exact ⟨⟨[A],by simp⟩,by simp [CyclePacking.totalGain]⟩

theorem commonDeletion : CommonDeletion := by
  intro q g hg
  obtain ⟨a,ha,signed⟩ := Paper.S5.spectrum q g hg
  obtain ⟨b,_,directed⟩ := Paper.S5.directedGains g hg
  refine ⟨max a b,ha.trans (le_max_left ..),?_⟩
  intro V I G _ _ _ _ hi
  constructor
  · intro f γ pack
    obtain ⟨X,hX,eq⟩ : ∃ X : Finset V, X.card ≤ a ∧
        {b | Realized f γ (univ \ X) b} = (gains f γ (univ \ X) : Set G) := by
      by_cases lo : 2 ≤ Fintype.card G
      · exact signed f γ lo hi pack
      have := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card G ≤ 1 by omega)
      refine ⟨∅,by simp,?_⟩
      ext y
      rw [Subsingleton.elim y 0]
      exact iff_of_true Realized.zero (AddSubgroup.zero_mem _)
    refine ⟨X,hX.trans (le_max_left ..),eq,fun gap top ↦ gap ?_⟩
    apply Set.eq_univ_of_forall
    intro y
    have mem : y ∈ (gains f γ (univ \ X) : Set G) := by simp [top]
    rw [← eq] at mem
    exact Realized.mono mem (subset_univ _)
  intro D
  by_cases full : packingGains D = Set.univ
  · refine ⟨∅,by simp,cycleSpan (H := ⊤) ?_⟩
    change gainSpectrum (D.deleteVerts ∅) = _
    rw [IP.Spectrum.deletion_eq,sdiff_empty,spectrumOn_univ]
    exact full
  have lo : 2 ≤ Fintype.card G := by
    by_contra! h
    have := Fintype.card_le_one_iff_subsingleton.mp (show Fintype.card G ≤ 1 by omega)
    exact full (Set.eq_univ_of_forall fun g ↦ ⟨⟨[],by simp⟩,Subsingleton.elim ..⟩)
  obtain ⟨X,H,hX,_,eq⟩ := directed G lo hi V I D full
  exact ⟨X,hX.trans (le_max_right ..),cycleSpan eq⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks
