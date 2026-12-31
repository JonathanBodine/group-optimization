import GeneralDeltaIP.FlowCover.Step

/-! # The two extreme frontiers and their accumulated marks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

variable [Fintype G] {m : ℕ}

namespace Plan

variable (s : Plan J E m) {X Y : J.Level} {i : Fin J.s} {v : Fin J.n}
  {k : Fin 3} {a : Bool}

theorem initial : s.hist univ = J.x := by
  funext i
  simp [hist,paid,past,pending]

theorem final_hist : s.hist ∅ = s.u := by
  funext i
  by_cases ne : s.u i = J.x i
  · simp [hist,ne]
  obtain ⟨out,eq,hy⟩ := s.changed ne
  have nz := (s.small i out hy).2.1
  have diff : (J.T i).q (s.y i) ≠ (J.T i).q (J.x i) := sub_ne_zero.mp nz
  have many := Partition.little _ _ ((J.T i).valid _) ((J.T i).valid _) diff
  have yes : J.paid ∅ i := by
    apply many.trans
    apply card_le_card
    apply Partition.confined (S := past (∅ : J.Level)) (z := s.y) s.ready.valid
    rintro ⟨k,v,a,_,hv,_⟩
    simp [past,pending] at hv
  simp [hist,yes]

theorem first : s.node univ = s.Q.first := by
  have base : J.front univ s.u = J.x := by
    funext i
    simp [front,straddles,past,pending]
  change s.node univ = J.startNode
  rw [node,base,s.initial,net_eq,sub_self]
  rfl

theorem last : s.node ∅ = s.Q.last := by
  have base : J.front ∅ s.u = J.x := by
    funext i
    simp [front,straddles,past,pending]
  have h := s.disjoint.net
  rw [s.combine,net_eq,s.trace.best.1.2] at h
  change s.node ∅ = J.stopNode s.d
  rw [node,base,s.final_hist]
  change ((∅ : J.Level),J.x,J.net s.u) = (∅,J.x,J.a - mark J.T J.x - J.net s.d)
  rw [h,add_sub_cancel_left]

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
