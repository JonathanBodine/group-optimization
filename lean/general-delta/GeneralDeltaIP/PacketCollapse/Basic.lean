import GeneralDeltaChallenges.PacketProject
import GeneralDeltaIP.TrackParts.Results
import GeneralDeltaIP.PacketShort.Results

/-! # A shorter return after projection of a packet -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Track

theorem collapse_of_project (proj : Project) (sub : Restrict) : Collapse := by
  intro R C S T K J A n m k L M g H ref p x b good family bad
  obtain ⟨r,lt,i,j,seg,ne,loop⟩ := shorter g p good bad
  let y := fun u ↦ x u ∘ j
  have left (u : Fin k) : contacts M (p (i 0)) (y u 0) := by
    have h := (family.visit (j 0) u).1
    rw [← seg.left] at h
    exact h
  have right (u : Fin k) : contacts M (p (i (Fin.last (r+1)))) (y u (Fin.last r)) := by
    have h := (family.visit (j (Fin.last r)) u).2
    rw [← seg.right] at h
    exact h
  have cross : ∃ e, crosses e (start M (p ∘ i) y) (finish M (p ∘ i) y) := by
    by_cases has : Nonempty (Fin k)
    · obtain ⟨u⟩ := has
      obtain ⟨a,ha,_⟩ := (left u).1
      obtain ⟨z,hz,_⟩ := (right u).1
      obtain ⟨t,_,⟨low,high⟩ | ⟨high,low⟩⟩ :=
        distinctPieces L M g H ref _ _ ne loop.1 ⟨a,ha⟩ ⟨z,hz⟩
      · exact ⟨true,fun s v ↦ (low _ (left s)).trans (high _ (right v))⟩
      exact ⟨false,fun s v ↦ (low _ (right v)).trans (high _ (left s))⟩
    exact ⟨false,fun s ↦ (has ⟨s⟩).elim⟩
  obtain ⟨e,he⟩ := cross
  exact ⟨r,lt,g ∘ p ∘ i,y,e,loop,
    proj L M g H ref (p ∘ i) y e (sub M p x b family i j seg e he)⟩

end GroupOptimization.GeneralDeltaIP.Packet
