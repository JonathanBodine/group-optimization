import GeneralDeltaChallenges.CliqueTerminalRepair

/-! # A common terminal evaluation in a family of pair readings -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations
open scoped Classical

/-- A pair reading vanishes on a coordinate unit only if that coordinate
is absent or cancels. In particular a nonzero value needs an endpoint. -/
private theorem endpoint {M : Type} {x y z : M}
    (nz : (Pi.single x 1 : Bits M) y + (Pi.single x 1 : Bits M) z ≠ 0) :
    x = y ∨ x = z := by
  by_contra! miss
  exact nz (by simp [miss.1.symm,miss.2.symm])

theorem anchor : Anchor := by
  intro I M _ _ p h many tests
  obtain ⟨_,i,rfl⟩ := Set.nonempty_of_ncard_ne_zero
    (show (Set.range p).ncard ≠ 0 by omega)
  obtain ⟨a,b,read⟩ := tests i
  by_cases ia : p i = p a
  · exact ⟨b,fun v ↦ add_right_cancel (show h v + v (p i) = v (p b) + v (p i) by
      rw [read,ia,add_comm])⟩
  by_cases ib : p i = p b
  · exact ⟨a,fun v ↦ add_right_cancel (show h v + v (p i) = v (p a) + v (p i) by
      rw [read,ib])⟩
  by_cases ab : p a = p b
  · refine ⟨i,fun v ↦ add_right_cancel (show h v + v (p i) = v (p i) + v (p i) by
      rw [read,ab,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero])⟩
  -- A fourth point would force a pair to have at least three distinct endpoints.
  have miss : ¬ Set.range p ⊆ {p i,p a,p b} := by
    intro sub
    have eq : ({p i,p a,p b} : Set M).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [ia,ib]),Set.ncard_pair ab]
    have le := Set.ncard_le_ncard sub
    omega
  obtain ⟨_,⟨j,rfl⟩,out⟩ := Set.not_subset.mp miss
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at out
  obtain ⟨c,d,next⟩ := tests j
  have ci : p i = p c ∨ p i = p d := by
    apply endpoint
    rw [← next]
    have hi := read (Pi.single (p i) 1)
    intro zero
    simp [out.1] at zero
    simp [Ne.symm ia,Ne.symm ib,zero] at hi
  have ca : p a = p c ∨ p a = p d := by
    apply endpoint
    rw [← next]
    have ha := read (Pi.single (p a) 1)
    simp [ia,Ne.symm ab] at ha
    simp [out.2.1,ha]
  have cb : p b = p c ∨ p b = p d := by
    apply endpoint
    rw [← next]
    have hb := read (Pi.single (p b) 1)
    simp [ib,ab] at hb
    simp [out.2.2,hb]
  grind

end GroupOptimization.GeneralDeltaIP.Clique
