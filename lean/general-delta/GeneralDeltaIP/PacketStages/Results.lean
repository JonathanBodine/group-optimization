import GeneralDeltaChallenges.PacketStages
import GeneralDeltaIP.PacketBarrier.Results
import GeneralDeltaIP.PacketCollapse.Results
import GeneralDeltaIP.TrackAgreement.Results

/-! # Refining all simple itineraries of one length at a time -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Track Border
open scoped Classical

theorem simultaneous : Simultaneous := by
  intro h s
  obtain ⟨r,one⟩ := barrier h s
  refine ⟨r,?_⟩
  intro R C S T K _ _ _ n A L good hs ht tightL compat
  let paths := {p : Fin (s+2) → K | simple p}
  choose! F size hit using fun p hp ↦ one L p good hs ht tightL compat hp
  let cuts := ⋃ p ∈ paths, F p
  refine ⟨fun _ ↦ cuts,?_,?_⟩
  · intro a
    have count : paths.ncard ≤ Fintype.card K ^ (s+2) := by
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] using
        Set.ncard_le_card paths
    exact (Interpolation.unionBound paths F r size).trans (Nat.mul_le_mul_right r count)
  intro p hp k x b fam bound
  obtain ⟨c,hc,low,high⟩ := hit p hp x b fam bound
  exact ⟨c,Set.mem_iUnion₂.mpr ⟨p,hp,hc⟩,low,high⟩

theorem advance : Advance := by
  intro R C S T K J A n s L M g H ref earlier guard m k small p x b loop fam
  by_cases simpleOld : simple (g ∘ p)
  · have old := project L M g H ref p x b fam
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ small) with lt | rfl
    · exact earlier lt _ _ _ simpleOld old
    exact lt_of_not_ge (fun large ↦ survive L M g H ref p x b loop fam
      (guard _ simpleOld x b old large))
  obtain ⟨r,lt,a,y,e,cycle,sub⟩ := collapse L M g H ref p x b loop fam simpleOld
  have bound := earlier (lt.trans_le (Nat.le_of_lt_succ small)) a y e cycle sub
  unfold count at *
  omega

theorem stages : Stages := by
  intro h s
  induction s with
  | zero =>
    obtain ⟨k,base⟩ := prepare h
    refine ⟨k,?_⟩
    intro R C S T _ _ _ _ hs ht A good
    obtain ⟨K,inst,n,L,size,tightL,compat⟩ := base hs ht A good
    exact ⟨K,inst,n,L,size,tightL,compat,fun {_ _} lt ↦ (Nat.not_lt_zero _ lt).elim⟩
  | succ s ih =>
    obtain ⟨k,base⟩ := ih
    obtain ⟨r,cut⟩ := simultaneous h s
    refine ⟨k * 2^(k^(s+2) * r),?_⟩
    intro R C S T _ _ _ _ hs ht A good
    obtain ⟨K,inst,n,L,size,tightL,compat,earlier⟩ := base hs ht A good
    obtain ⟨H,few,guard⟩ := cut L good hs ht tightL compat
    obtain ⟨J,inst',M,g,bound,ref⟩ := refineLists L H _ few
    obtain ⟨_,tightM,compatM⟩ := retain L M g H ref
    refine ⟨J,inst',n,M,?_,tightM tightL,compatM compat,advance L M g H ref earlier guard⟩
    exact bound.trans (Nat.mul_le_mul size (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left size _))))

end GroupOptimization.GeneralDeltaIP.Packet
