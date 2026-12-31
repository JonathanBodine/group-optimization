import GeneralDeltaChallenges.RingsAcross
import GeneralDeltaIP.TerraceWindow.Results

/-! # A strip before all the protected seams -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

theorem ringedOf (window : OpenStrip) (stay : Stay) (rowTied : KeepRow)
    (across : Across) (upward : Upward) (test : Tested) : Rings.Ringed := by
  intro E V _ _ d m n l s w t G S f u p lv room size Q few
  have height : n ≤ l := le_trans (Nat.le_add_right _ _) size
  have onRim : ∀ x ∈ G.rim, f x = 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := lv.rim hx
    exact lv.deep.rim a
  obtain ⟨i,j,pos,ij,low,wide,off⟩ :=
    Terrace.clearBand G S (fun x ↦ f x / 2) Q s n w few room
  obtain ⟨win,apart,eq,change⟩ := window G S p f i j n onRim
    (fun x ↦ by have := lv.deep.bottom x; omega) pos low
  let A := row G S f i j
  let B := gap G S f i j
  refine ⟨A,B,win,apart,by rwa [eq],?_⟩
  intro P _ c collapse narrow
  obtain ⟨first,strict⟩ := change P c collapse
  have high := stay lv.deep height first
  let H := active G S A B P
  let U := Set.range c
  have rows : ∀ k, i ≤ k → k ≤ j →
      (slice f U k).Nonempty ∧ Tied (c ∘ G.a) (c ∘ G.b) H (slice f U k) := by
    intro k ik kj
    obtain ⟨⟨x,hx⟩,tied⟩ := lv.low k (pos.trans_le ik) (kj.trans_lt low)
    exact ⟨⟨c x,(first.move.level x).trans hx,Set.mem_range_self x⟩,rowTied first k tied⟩
  obtain ⟨L,layers,count⟩ := across _ _ H f U i j high.graded rows
  have cut := narrow _ _ _ _ L strict layers (wide.trans count.ge)
  apply test (reroute G c) S A B P high lv.rim (by omega) size
  intro k nk _
  refine upward _ _ H f U _ _ i j w high.graded
    (fun e _ ↦ ⟨Set.mem_range_self _,Set.mem_range_self _⟩) ij ?_ ?_ cut
  · rintro _ ⟨x,rfl⟩
    rw [lv.deep.rim x]
    omega
  intro x hx
  change f x = 2*k at hx
  omega

end GroupOptimization.GeneralDeltaIP.Rings
