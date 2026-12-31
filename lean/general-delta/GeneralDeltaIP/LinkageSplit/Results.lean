import GeneralDeltaChallenges.LinkageHalves
import GeneralDeltaIP.WallGraphSector.Results

/-! # Cutting a connected set at its only separator vertex -/

namespace GroupOptimization.GeneralDeltaIP.Linkage

open WallGraph Traversal Relations
open scoped Classical

/-- Extend a potential across the other side by the value at the contact. -/
private theorem at_contact {E V : Type} {a b : E → V} {S T : Set V}
    (conn : whole a b S) (sub : T ⊆ S) (u : V)
    (exit : ∀ i ∈ T, ∀ j ∈ S, j ∉ T → Adj a b Set.univ i j → i = u) :
    whole a b T := by
  intro w same
  let z : Bits V := fun i ↦ if i ∈ T then w i else w u
  have inside (i) (hi : i ∈ T) : z i = w i := ite_eq_left hi
  have flat : ∀ i ∈ S, ∀ j ∈ S, Adj a b Set.univ i j → z i = z j := by
    intro i si j sj edge
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · exact (inside i hi).trans ((same i hi j hj edge).trans (inside j hj).symm)
      rw [inside i hi, exit i hi j sj hj edge]
      exact (ite_eq_right hj).symm
    by_cases hj : j ∈ T
    · rw [inside j hj, exit j hj i si hi edge.flip]
      exact ite_eq_right hi
    simp [z,hi,hj]
  intro i hi j hj
  rw [← inside i hi, ← inside j hj]
  exact conn z flat i (sub hi) j (sub hj)

theorem split : Split := by
  intro E V a b A B D K S u barrier conn unique
  have only (i) (hi : i ∈ K) (si : i ∈ S) : i = u :=
    Set.mem_singleton_iff.mp (unique ▸ (show i ∈ K ∩ S from ⟨hi,si⟩))
  constructor
  · apply at_contact conn Set.inter_subset_left u
    intro i hi j sj out edge
    rcases hi.2 with di | ki
    · exact (out ⟨sj,barrier.stop i di j edge⟩).elim
    exact only i ki hi.1
  apply at_contact conn Set.sdiff_subset u
  intro i hi j sj out edge
  have dj : j ∈ D := by_contra fun h ↦ out ⟨sj,h⟩
  exact only i ((barrier.stop j dj i edge.flip).resolve_left hi.2) hi.1

end GroupOptimization.GeneralDeltaIP.Linkage
