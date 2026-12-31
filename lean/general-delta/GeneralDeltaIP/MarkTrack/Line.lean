import GeneralDeltaChallenges.MarkStage
import GeneralDeltaIP.MarkJoin.Basic

/-! # Connected intervals along a simple path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {E : Set ι} {d m : ℕ}
    {l : Fin m → V} {W R : Set V} {A : Fin 3 → Fin 3 → Set V}
    {g : Fin 3 → Fin 3 → ℕ} {Z : Fin 3 → Set ℕ}
    {I J : Set ℕ} {X Y U T : Set V}

theorem LinkSets.symm (h : LinkSets G E X Y) : LinkSets G E Y X := by
  obtain ⟨x,hx,y,hy,edge⟩ := h
  exact ⟨y,hy,x,hx,edge.symm⟩

theorem LinkSets.mono (h : LinkSets G E X Y) (x : X ⊆ U) (y : Y ⊆ T) :
    LinkSets G E U T := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  exact ⟨u,x hu,v,y hv,edge⟩

theorem Joined.link (hx : Joined G E X) (hy : Joined G E Y) (h : LinkSets G E X Y) :
    Joined G E (X ∪ Y) := by
  obtain ⟨u,hu,v,hv,edge⟩ := h
  exact hx.bridge hy hu hv (.inr edge)

theorem track_range (l : Fin m → V) (I : Set ℕ) : track l I ⊆ Set.range l := by
  rintro v ⟨i,_,hi⟩
  exact ⟨i,hi⟩

theorem track_mono (l : Fin m → V) (sub : I ⊆ J) : track l I ⊆ track l J := by
  rintro v ⟨i,h,hi⟩
  exact ⟨i,sub h,hi⟩

theorem Line.disjoint (line : Line G E l) (dis : Disjoint I J) :
    Disjoint (track l I) (track l J) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  exact Set.disjoint_left.mp dis hi ((line.1 eq) ▸ hj)

theorem Line.joined (line : Line G E l) (it : Interval m I) :
    Joined G E (track l I) := by
  intro P step
  have walk (i j : Fin m) (hi : i.val ∈ I) (hj : j.val ∈ I) (le : i.val ≤ j.val) :
      P (l i) ↔ P (l j) := by
    have reach (k : ℕ) (h : i.val ≤ k) : ∀ hk : k ≤ j.val,
        P (l i) ↔ P (l ⟨k,lt_of_le_of_lt hk j.isLt⟩) := by
      induction k, h using Nat.le_induction with
      | base => exact fun _ ↦ Iff.rfl
      | succ k h ih =>
        intro hk
        let a : Fin m := ⟨k,by omega⟩
        let b : Fin m := ⟨k+1,by omega⟩
        have x : l a ∈ track l I := ⟨a,it.2 _ hi _ hj _ h (by change k ≤ j.val; omega),rfl⟩
        have y : l b ∈ track l I := ⟨b,it.2 _ hi _ hj _ (by change i.val ≤ k+1; omega) hk,rfl⟩
        have edge := line.2 a b rfl
        exact (ih (by omega)).trans ⟨step _ x _ y edge,step _ y _ x edge.symm⟩
    exact reach _ le le_rfl
  rintro _ ⟨i,hi,rfl⟩ h _ ⟨j,hj,rfl⟩
  rcases le_total i.val j.val with ij|ji
  · exact (walk i j hi hj ij).mp h
  exact (walk j i hj hi ji).mpr h

theorem Stage.link (st : Stage G E d m l W R A g Z) {i j : Fin 3} (hj : j.val < d)
    (hit : g i j ∈ I) : LinkSets G E (A i j) (track l I) := by
  obtain ⟨u,hu,h⟩ := st.endEdge i j hj
  exact ⟨u,hu,_,⟨⟨_,st.pos.onLine i j hj⟩,hit,rfl⟩,h⟩

theorem Stage.disjoint (st : Stage G E d m l W R A g Z) {i j k h : Fin 3}
    (ne : (i,j) ≠ (k,h)) (one : j.val < d ∨ h.val < d) :
    Disjoint (A i j) (A k h) := by
  refine Set.disjoint_left.mpr fun v a b ↦ ?_
  have hit := st.sep _ _ _ _ ne (show v ∈ A i j ∩ A k h from ⟨a,b⟩)
  exact one.elim (fun x ↦ Set.disjoint_left.mp (st.clear i j x) a hit)
    fun x ↦ Set.disjoint_left.mp (st.clear k h x) b hit

theorem Stage.diff (st : Stage G E d m l W R A g Z) {i j k h : Fin 3} (ne : j ≠ h) :
    Disjoint (A i j) (A k h) := by
  have := st.pos.degree
  exact st.disjoint (by simp [ne]) (by omega)

theorem Stage.offTrack (st : Stage G E d m l W R A g Z) (i j : Fin 3) (I : Set ℕ) :
    Disjoint (A i j) (track l I) := (st.free i j).mono_right (track_range ..)

end GroupOptimization.GeneralDeltaIP.Mark
