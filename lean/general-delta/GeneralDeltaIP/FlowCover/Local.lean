import GeneralDeltaIP.FlowCover.Front

/-! # Moves internal to a piece meet all restrictions of the child problem -/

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

theorem inside (ne : s.localPart X Y i ≠ J.x i) :
    J.payNow X Y i ∧ i ∉ s.busy X Y ∧ s.localPart X Y i = s.u i ∧ s.u i ≠ J.x i := by
  by_cases time : J.payNow X Y i
  · by_cases hi : i ∈ s.busy X Y
    · exact (ne (by simp [localPart,token,time,setAside,hi])).elim
    have eq : s.localPart X Y i = s.u i := by simp [localPart,token,time,setAside,hi]
    exact ⟨time,hi,eq,eq ▸ ne⟩
  exact (ne (by simp [localPart,token,time])).elim

theorem allowed_local {π σ U} (p : s.A.PieceData s.R s.H s.b X Y π σ U) :
    J.allowed ((s.trial X Y).live s.d s.H s.τ) U (s.localPart X Y) := by
  intro i hi
  obtain ⟨time,idle,eq,ne⟩ := s.inside hi
  obtain ⟨out,ey,ny⟩ := s.changed ne
  obtain ⟨freq,_,_,_,_,cheap⟩ := s.small i out ny
  refine ⟨mem_filter.mpr ⟨mem_univ _,freq,s.disjoint.symm i ne,?_,time⟩,?_⟩
  · simp [trial,guess,setAside,idle]
  rw [eq,ey]
  have nX : i ∉ s.R.busy s.W X := fun h ↦ idle (mem_union_left _ h)
  have nY : i ∉ s.R.busy s.W Y := fun h ↦ idle (mem_union_right _ h)
  apply covered s.ready s.trace s.both nX nY p
  intro k v a h nz
  exact ⟨not_not.mp (mt (s.paid_at nX h nz).mpr time.1),
    (s.paid_at nY h nz).mp time.2,cheap k v a h nz⟩

theorem cheap_local (X Y : J.Level) :
    J.inexpensive s.D s.N (s.b/32) (s.localPart X Y) := by
  intro i hi
  obtain ⟨_,_,eq,ne⟩ := s.inside hi
  obtain ⟨out,ey,ny⟩ := s.changed ne
  obtain ⟨_,_,bounds,price,base,_⟩ := s.small i out ny
  rw [eq,ey]
  exact ⟨bounds,price,base⟩

end Plan

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
