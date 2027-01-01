import GeneralDeltaChallenges.AstraPlanarMoves
import GeneralDeltaChallenges.AstraPlanarTables

/-! # The integral input presentation of Definition 12.1 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open Matrix Polyhedra Finset FlowPrivate ResiduePatterns
open GroupOptimization.GeneralDeltaIP.Flow Flow.Tables Flow.Tables.Instance GainGraphs
open Paper.S6.Tables
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Flow.Tables.Instance G}
  {y z : J.Word} {I : Type} {D : J.Series I} {S T : Finset I}

theorem integral_iff (T : Menu G) :
    Balance.Exchange T ↔ Exchange (Set.range T.entry) := by
  constructor
  · rintro h _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨d,v,a,w,q,g,c,steps,sub⟩ := h i j
    refine ⟨⟨d,v,a⟩,w,q,g,c,steps,fun S ↦ ?_⟩
    obtain ⟨k,key,label,cost⟩ := sub S
    exact ⟨_,⟨k,by simp only [Menu.entry,key,label]⟩,cost⟩
  intro h i j
  obtain ⟨D,w,q,g,c,steps,sub⟩ := h (T.entry i) (Set.mem_range_self _) (T.entry j)
    (Set.mem_range_self _)
  refine ⟨D.n,D.step,D.label,w,q,g,c,steps,fun S ↦ ?_⟩
  obtain ⟨p,⟨k,eq⟩,le⟩ := sub S
  obtain ⟨key,label,rfl⟩ := Ports.Entry.mk.inj eq
  exact ⟨k,key,label,le⟩

theorem integralSteps {T : Menu G} (h : T.Exchange) : Balance.Exchange T := by
  intro i j
  obtain ⟨d,v,a,w,q,g,c,steps,sub⟩ := h i j
  refine ⟨d,v,a,fun l ↦ w l,q,g,by simp only [← Int.cast_sum,c,Int.cast_sub],steps,fun S ↦ ?_⟩
  obtain ⟨_,⟨k,key,label,rfl⟩,le⟩ := sub S
  exact ⟨k,key,label,by simpa only [Int.cast_add,Int.cast_sum] using (Int.cast_le (R := ℚ)).mpr le⟩

end GroupOptimization.GeneralDeltaIP.Astra.Planar
