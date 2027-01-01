import GeneralDeltaIP.AstraPlanar.Pegs

/-! # Connecting a split-grid arc through a boundary peg -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Planar

open FlowScalar ResiduePatterns FlowPrivate Paper.S6.Tables Paper.S6.Planar GroupSFM GroupSFM.Machine
open GroupConstrainedIP
open scoped Classical
namespace Network
open Set
variable {a b c z : Point} {U T : Set Point}
namespace GridFlow
variable {p m : ℕ} {e f : Arc p m} {u v : Node} {L : Layout}
variable {j : Arc L.p L.m}

def inside (L : Layout) (j : Arc L.p L.m) := extra L (tail j) ∪ extra L (head j) ∪ segment j

theorem inside_window (hz : z ∈ inside L j) : window L.p L.m z := by
  rcases hz with (h|h)|h
  · exact extra_window (endpoints j).1 h
  · exact extra_window (endpoints j).2.1 h
  · exact segment_window h

theorem inside_unique {k : Arc L.p L.m} (a : z ∈ inside L j) (b : z ∈ inside L k) : j = k := by
  rcases a with (a|a)|a <;> rcases b with (b|b)|b
  all_goals first
    | exact cross a b
    | exact (extra_off a b).elim
    | exact (extra_off b a).elim
    | obtain ⟨i,h,g⟩ := extra_unique a b; exact slot_eq (i:=i) (by tauto) (by tauto)

theorem off_cell (r a b) : loc L.p (.inr (b,r,a)) ∉ inside L j := by
  have h := loc_y (p:=L.p) b r a
  have ex (v : Node) : loc L.p (.inr (b,r,a)) ∉ extra L v := by
    rcases v with i|i
    · rintro (u|u)
      · exact not_lt.mpr h.le (fan_iff.mp u).2.1
      · rw [mem_singleton_iff] at u
        cases loc_inj L.p u
    · exact notMem_empty _
  rintro ((e|e)|e)
  · exact ex _ e
  · exact ex _ e
  · exact avoids _ _ e

theorem off_place (v) : place L v ∉ inside L j := by
  induction v using Fin.addCases with
  | left i =>
    rw [place_port]
    exact fun h ↦ lt_irrefl 0 (inside_window h).2.1
  | right i =>
    rw [place_internal]
    exact off_cell _ _ _

theorem attach {b r a k} {U : Set Point} (vis : Visible L.p L.m (.inr (b,r,a)))
    (t : Track (loc L.p (.inl k)) (loc L.p (.inr (b,r,a))) U)
    (above : ∀ z ∈ U, 1 ≤ z.2) :
    Track (place L (L.addr (.inl k))) (place L (L.addr (.inr (b,r,a)))) (extra L (.inl k) ∪ U) := by
  rw [cell_place vis]
  have h := loc_y (p:=L.p) b r a
  refine (spoke_track L k).glue t ?_ ?_ ?_ ?_
  · rw [marker]
    intro e
    have eq : 0 = (loc L.p (.inr (b,r,a))).2 := congrArg Prod.snd e
    linarith
  · rw [marker]
    exact fun e ↦ not_le.mpr zero_lt_one (above _ e)
  · exact fun e ↦ not_lt.mpr h.le (fan_iff.mp e).2.1
  · exact Set.disjoint_left.mpr fun z e f ↦ not_lt.mpr (above _ f) (fan_iff.mp e).2.1

theorem trace (L : Layout) (j : Arc L.p L.m) :
    Track (place L (L.addr (tail j))) (place L (L.addr (head j))) (inside L j) := by
  have t := track j
  obtain ⟨h,g,_,a⟩ := endpoints j
  unfold inside
  cases ht : tail j <;> cases hh : head j <;> rw [ht] at h t a <;> rw [hh] at g t a
  · simp at a
  · rename_i k w
    rcases w with ⟨b,r,c⟩
    rw [show extra L (.inr (b,r,c)) = ∅ by rfl,union_empty]
    exact attach g t (fun _ e ↦ segment_ge e)
  · rename_i w k
    rcases w with ⟨b,r,c⟩
    rw [show extra L (.inr (b,r,c)) = ∅ by rfl,empty_union]
    exact (attach h t.symm (fun _ e ↦ segment_ge e)).symm
  · rename_i w y
    rcases w with ⟨b,r,c⟩
    rcases y with ⟨d,s,q⟩
    rw [cell_place h,cell_place g]
    simpa [extra] using t

end GridFlow
end Network

end GroupOptimization.GeneralDeltaIP.Astra.Planar
