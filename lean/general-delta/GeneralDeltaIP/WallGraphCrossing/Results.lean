import GeneralDeltaChallenges.WallGraphLink

/-! # A common vertex of the separated shores meets the belt -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Relations WallRegion Clique
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {v : V}

private theorem other_end (live : Live (graph a b)) (hv : v ∈ vertices a b X) :
    ∃ e ∈ X, ∃ u ∈ vertices a b Set.univ, u ≠ v ∧
      ∀ p, cuts a b p e = p v + p u := by
  have different (e : M) : a e ≠ b e := by
    obtain ⟨_,⟨p,rfl⟩,nz⟩ := live e
    intro eq
    apply nz
    change p (a e) + p (b e) = 0
    rw [eq,CharTwo.add_self_eq_zero]
  rcases hv with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
  · exact ⟨e,he,b e,.inr ⟨e,Set.mem_univ _,rfl⟩,(different e).symm,fun _ ↦ rfl⟩
  exact ⟨e,he,a e,.inl ⟨e,Set.mem_univ _,rfl⟩,different e,fun p ↦ add_comm (p (a e)) _⟩

theorem crossing_of_robust (conn : Robust) : Crossing := by
  intro M V a b I O B live whole dis cover split v hv
  by_contra away
  obtain ⟨i,hi,u,hu,nu,readI⟩ := other_end live hv.1
  obtain ⟨j,hj,w,hw,nw,readO⟩ := other_end live hv.2
  let p : Bits V := Pi.single v 1
  have vanishes (e : M) (na : a e ≠ v) (nb : b e ≠ v) : cuts a b p e = 0 := by
    change p (a e) + p (b e) = 0
    simp [p,Pi.single_eq_of_ne na,Pi.single_eq_of_ne nb]
  have support : ∀ e ∉ I ∪ O, cuts a b p e = 0 := by
    rw [cover]
    intro e he
    have mem := not_not.mp (show ¬ e ∉ B from he)
    exact vanishes e (fun eq ↦ away (.inl ⟨e,mem,eq⟩)) (fun eq ↦ away (.inr ⟨e,mem,eq⟩))
  obtain ⟨q,eq⟩ := split _ ⟨p,rfl⟩ support
  have flat : ∀ e ∈ (Set.univ : Set M), a e ∉ ({v} : Set V) → b e ∉ ({v} : Set V) →
      q (a e) = q (b e) := by
    intro e _ na nb
    have zero : q (a e) + q (b e) = 0 := by
      refine (congrFun eq e).trans ?_
      by_cases h : e ∈ I
      · exact (Set.indicator_of_mem h _).trans (vanishes e na nb)
      exact Set.indicator_of_notMem h _
    exact add_right_cancel (zero.trans (CharTwo.add_self_eq_zero _).symm)
  have same := conn a b _ whole {v}
    (fun _ h _ k ↦ (Set.mem_singleton_iff.mp h.2).trans (Set.mem_singleton_iff.mp k.2).symm)
    q flat u hu nu w hw nw
  have left := congrFun eq i
  have right := congrFun eq j
  rw [Set.indicator_of_mem hi,readI,readI,same] at left
  rw [Set.indicator_of_notMem (Set.disjoint_right.mp dis hj),readO] at right
  rw [right] at left
  simp [p,Pi.single_eq_of_ne nu] at left

end GroupOptimization.GeneralDeltaIP.WallGraph
