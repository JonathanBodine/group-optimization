import GeneralDeltaIP.MarkedOrientation.Null
import GeneralDeltaIP.NullDirection.Results
import GeneralDeltaChallenges.Coupled

/-!
# Width transfer from a uniform centered packing estimate

The larger modulus and the prime are chosen before the instance.
The primitive direction may depend on it. Only the binary word gains
and the marked packing bound enter the concluding contradiction.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix SignedCopies

theorem transfer_width (lower : MarkedWidth) (center : TraceCenter) : CenteredReduction := by
  intro estimates r d Q hr hd hQ K hK
  obtain ⟨M,hM,rule⟩ := nullDirection Q hQ K hK
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (max d M + 1)
  obtain ⟨b,upper⟩ := estimates r d M p hd hM (by omega) hp
  obtain ⟨H,hH,lower⟩ := lower r d p b hp (by omega)
  refine ⟨H,hH,?_⟩
  intro N h T W stack face wide
  by_contra narrow
  obtain ⟨a,ha,null⟩ := rule T W narrow p hp
  have hn : 0 < N := by
    obtain ⟨I,_⟩ := stack.pivot
    exact Nat.zero_lt_of_lt (I (.inr ⟨0,by omega⟩)).isLt
  obtain ⟨n,e,E,π,lift,pack⟩ := upper T hn stack.tu stack.full
  obtain ⟨z,bz,ker,hz,near⟩ := center T E π W hM stack.tu stack.full lift face
  have s := stack.reorient (around_unit bz)
  exact lower _ _ s (around_wide bz ker wide) a ha
    (pack z bz ker near _ _ (around_null bz ker hz null))

end GroupOptimization.GeneralDeltaIP.Gain
