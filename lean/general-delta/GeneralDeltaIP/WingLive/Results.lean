import GeneralDeltaIP.WingPattern.Results
import GeneralDeltaIP.WingChart.Results

/-! # A live pivot cannot activate an extra coordinate

On an unexposed wing whose two live classes are singletons, exchanging
a slot for a live coordinate gives the departing slot a nonzero reading.
The opposite class survives, leaving no room for a third live label.
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary
open scoped Classical

variable {ι : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)} {D : Set ι}

theorem live_count (small : Singleton) (hc : ThreeConnected U) (hd : cutOrder U D = 2)
    (hn : Unexposed U D) (P : Chart U D) :
    Nat.card ↥{i | i ∈ D ∧ P.Live i} ≤ 2 := by
  obtain ⟨I,J,h⟩ := hasClasses U D P hd (hn P)
  have first := small U D P I J hc hd hn h
  have second := small U D P J I hc hd hn h.rev
  have sub : {i | i ∈ D ∧ P.Live i} ⊆ I ∪ J := fun _ hi ↦ (h.live_iff hi.1).mp hi.2
  rw [Nat.card_coe_set_eq] at first second ⊢
  exact (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le I J).trans (by omega))

theorem no_new (small : Singleton) (hc : ThreeConnected U) (hd : cutOrder U D = 2)
    (hn : Unexposed U D) (P : Chart U D) {i e z : ι}
    (hi : i ∈ P.slots) (he : e ∈ D) (live : P.Live e) (hit : P.row i e = 1)
    (hz : z ∈ D) (out : z ∉ P.slots) (zero : ¬ P.Live z) : P.row i z = 0 := by
  by_contra nonzero
  obtain ⟨I,J,h⟩ := hasClasses U D P hd (hn P)
  obtain ⟨j,hj,x,hx,xe,xj⟩ : ∃ j ∈ D, ∃ x ∈ P.space, x e = 0 ∧ x j = 1 := by
    rcases (h.live_iff he).mp live with left | right
    · obtain ⟨j,hj⟩ := h.second
      obtain ⟨x,hx,a,b⟩ := h.attain 0 1
      exact ⟨j,h.right hj,x,hx,a _ left,b _ hj⟩
    obtain ⟨j,hj⟩ := h.first
    obtain ⟨x,hx,a,b⟩ := h.attain 1 0
    exact ⟨j,h.left hj,x,hx,b _ right,a _ hj⟩
  obtain ⟨y,hy,ne⟩ := live
  have pin {w : ι → ZMod 2} (hw : w ∈ P.space) (k : ι) (hk : k ∈ P.slots) : w k = 0 :=
    congrFun (LinearMap.mem_ker.mp hw.2) ⟨k,hk⟩
  have fresh : e ∉ P.slots := fun h ↦ ne (pin hy _ h)
  obtain ⟨Q,swap⟩ := exchange U D P i e hi he fresh hit
  have keep := swap.2.2.2.1 x hx
  rw [xe,zero_smul,add_zero] at keep
  have add := swap.2.2.2.1 y hy
  have yz : y z = 0 := by_contra fun h ↦ zero ⟨y,hy,h⟩
  have li : Q.Live i := ⟨_,add,by simpa [pin hy _ hi,P.entry i hi i hi] using ne⟩
  have lz : Q.Live z := ⟨_,add,by simpa [yz] using mul_ne_zero ne nonzero⟩
  have nj : x j ≠ 0 := by rw [xj]; exact one_ne_zero
  have lj : Q.Live j := ⟨x,keep,nj⟩
  have ij : i ≠ j := fun eq ↦ nj (eq ▸ pin hx _ hi)
  have iz : i ≠ z := fun eq ↦ out (eq ▸ hi)
  have jz : j ≠ z := fun eq ↦ zero ⟨x,hx,eq ▸ nj⟩
  have sub : ({i,j,z} : Set ι) ⊆ {k | k ∈ D ∧ Q.Live k} :=
    Set.insert_subset ⟨P.inside hi,li⟩ (Set.insert_subset ⟨hj,lj⟩
      (Set.singleton_subset_iff.mpr ⟨hz,lz⟩))
  have bound := live_count small hc hd hn Q
  rw [Nat.card_coe_set_eq] at bound
  have bad := (Set.ncard_le_ncard sub).trans bound
  simp [ij,iz,jz] at bad

end GroupOptimization.GeneralDeltaIP.Wing
