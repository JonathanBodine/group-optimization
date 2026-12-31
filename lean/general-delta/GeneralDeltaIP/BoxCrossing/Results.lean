import GeneralDeltaChallenges.BoxJump
import GeneralDeltaIP.BoxRect.Results

/-! # A clique minor from horizontal rows and connected rails -/

namespace GroupOptimization.GeneralDeltaIP.BoxGrid

open Grid Interior

namespace Crossing

variable {E : Type} {n p : ℕ} {a z : E → Vertex n} {R C : Bands n p}
    {h : Fin p → Fin (n+1)}

private theorem unique_band {i j : Fin p} {t : Fin (n+1)}
    (hi : R.In i t) (hj : R.In j t) : i = j := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact ((R.apart i j lt).not_ge (hj.1.trans hi.2)).elim
  · exact eq
  exact ((R.apart j i gt).not_ge (hi.1.trans hj.2)).elim

private theorem stop_mem (stops : Stops R h) (i : Fin p) : R.In i (h i) :=
  ⟨(stops i).1.le,(stops i).2.le⟩

private def row (h : Fin p → Fin (n+1)) (i : Fin p) : Set (Vertex n) :=
  {v | v.1 = h i}

private theorem separate (stops : Stops R h) (C : Bands n p) :
    Separate (fun i ↦ row h i ∪ rail C h i) := by
  rintro i j v (hi|hi) (hj|hj)
  · have eq : h i = h j := (show v.1 = h i from hi).symm.trans hj
    exact unique_band (eq ▸ stop_mem stops i : R.In i (h j)) (stop_mem stops j)
  · exact (hj.1 ⟨i,hi.symm⟩).elim
  · exact (hi.1 ⟨j,hj.symm⟩).elim
  exact unique_band hi.2 hj.2

private theorem contact (stops : Stops R h) (C : Bands n p) (i j : Fin p) :
    ∃ v ∈ row h i, ∃ w ∈ rail C h j, Adjacent v w := by
  have lo := (stops i).1
  have hi := (stops i).2
  let t : Fin (n+1) := ⟨(h i).val - 1,by omega⟩
  have prev : R.In i t := ⟨by simp only [t]; omega,by simp only [t]; omega⟩
  have miss : t ∉ Set.range h := by
    rintro ⟨k,eq⟩
    have same := unique_band (eq ▸ stop_mem stops k : R.In k t) prev
    subst k
    have := congrArg Fin.val eq
    simp only [t] at this
    omega
  let c : Fin (n+1) := ⟨C.lo j,Nat.lt_succ_of_le ((C.order j).trans (C.valid j))⟩
  exact ⟨(h i,c),rfl,(t,c),⟨miss,le_rfl,C.order j⟩,.inr ⟨rfl,.inr
    (show t.val + 1 = (h i).val by simp only [t]; omega)⟩⟩

private theorem tied_row (ord : Ordinary a z) (h : Fin p → Fin (n+1)) (i : Fin p) :
    Tied a z (row h i) := by
  intro x flat v hv w hw
  change v.1 = h i at hv
  change w.1 = h i at hw
  apply propagate _ _ (consecutive_of_edges a z _ x ord flat) v w (.inl (hv.trans hw.symm))
  intro u lo hi _ _
  rw [hv,hw,min_self] at lo
  rw [hv,hw,max_self] at hi
  exact le_antisymm hi lo

private theorem tied_union (ord : Ordinary a z) {S T : Set (Vertex n)}
    (s : Tied a z S) (t : Tied a z T) (adj : ∃ v ∈ S, ∃ w ∈ T, Adjacent v w) :
    Tied a z (S ∪ T) := by
  obtain ⟨v,hv,w,hw,step⟩ := adj
  intro x flat u hu u' hu'
  have same : x v = x w := consecutive_of_edges a z _ x ord flat v (.inl hv) w (.inr hw) step
  have constant (y) (hy : y ∈ S ∪ T) : x y = x v := by
    rcases hy with hs|ht
    · exact s x (fun e h k ↦ flat e (.inl h) (.inl k)) y hs v hv
    exact (t x (fun e h k ↦ flat e (.inr h) (.inr k)) y ht w hw).trans same.symm
  exact (constant u hu).trans (constant u' hu').symm

theorem assemble (rc : RailConnected) (cl : CliqueMinor) (ord : Ordinary a z)
    (stops : Stops R h) (jumps : Jumps a z R C h) :
    HasMinor (LinearMap.range (Clique.cuts a z)) (Clique.gradient p) := by
  refine cl a z (fun i ↦ row h i ∪ rail C h i) (separate stops C)
    (fun i ↦ ⟨(h i,0),.inl rfl⟩) (fun i ↦ tied_union ord (tied_row ord h i)
      (rc a z R C h ord stops jumps i) (contact stops C i i)) ?_
  intro i j _
  obtain ⟨v,hv,w,hw,step⟩ := contact stops C i j
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adjacentBridge a z ord v w step
  · exact ⟨e,.inl ⟨.inl hv,.inr hw⟩⟩
  exact ⟨e,.inr ⟨.inr hw,.inl hv⟩⟩

end Crossing

theorem crossing_of_rails (rc : RailConnected) (cl : CliqueMinor) : Crossing :=
  fun _ _ _ _ _ ord stops jumps ↦ Crossing.assemble rc cl ord stops jumps

end GroupOptimization.GeneralDeltaIP.BoxGrid
