import GeneralDeltaChallenges.RingsBarrier
import GeneralDeltaIP.RingsDeep.Results
import GeneralDeltaIP.RingsRooted.Results
import GeneralDeltaIP.TerraceInduced.Results
import GeneralDeltaIP.SurfaceDisk.Results

/-! # Using one ordered barrier in the frontier and the disk tests -/

namespace GroupOptimization.GeneralDeltaIP.Rings

open Scenery WallGraph
open scoped Classical

theorem partition : Partition := by
  intro E V I J d i j G S A B P p u f D K rim atCut miss q inj range
  let H := active G S A B P
  have cut := atCut.1
  refine ⟨⟨inj,?_,?_,?_⟩,?_,?_,miss⟩
  · intro x hx
    exact Set.disjoint_left.mp cut.apart hx (range ▸ Set.mem_range_self x)
  · rw [range]
    exact rim.trans cut.side
  · intro e he
    rw [range]
    have live : e.val ∈ H := ⟨he,fun h ↦ e.property (Or.inl h)⟩
    have edge := (Terrace.adjacent G.a G.b H (G.a e.val) (G.b e.val)).mpr
      ⟨e.val,live,Or.inl ⟨rfl,rfl⟩⟩
    by_cases ha : G.a e.val ∈ D
    · exact ⟨Or.inl ha,cut.stop _ ha _ edge⟩
    have hb : G.b e.val ∈ D := by
      by_contra off
      exact e.property (Or.inr ⟨live,ha,off⟩)
    exact ⟨cut.stop _ hb _ edge.flip,Or.inl hb⟩
  · exact fun e ↦ ⟨e.property.1.1.1,e.property.2⟩
  exact Set.disjoint_left.mpr fun _ he ↦ he.1.1.2

theorem transportBack : TransportBack := by
  intro E V _ _ d m n l a b H f u p deep D K i j h q lt hi atCut land R
  have away : Disjoint (vertices a b R) D := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨e,he,rfl⟩ | ⟨e,he,rfl⟩)
    · exact he.2.1
    exact he.2.2
  have clear : Disjoint (Set.range p) (D ∪ K) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ mem
    have high := deep.bottom x
    rcases mem with hd | hk
    · have low := atCut.2.1 _ hd
      omega
    have low := atCut.2.2.1 _ hk
    omega
  exact Surface.transfer (land.shift p H R ∅ (fun _ he ↦ he.1) (fun _ he ↦ he.1)
    away clear deep.annular (fun _ hs ↦ False.elim hs))

theorem tested : Tested := by
  intro E V _ _ d m n l w t G S A B P f u p deep rim pos high small
  obtain ⟨i,j,D,K,lo,gap,hi,bound,atCut⟩ := select deep pos high small
  have lt : i < j := by omega
  have miss (x) : p x ∉ D := by
    intro mem
    have low := atCut.2.1 _ mem
    have bottom := deep.bottom x
    omega
  let H := active G S A B P
  let R := rest G.a G.b H D
  cases card : K.ncard with
  | zero =>
    refine Or.inl ⟨↥K,inferInstance,D,Subtype.val,R,
      partition G S A B P p u f D K rim atCut miss (Subtype.val : K → V)
        Subtype.val_injective (by ext x; simp),Or.inl ?_⟩
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
    exact Nat.zero_le _
  | succ h =>
    obtain ⟨q,land⟩ := landing deep atCut lt card
    let L := annulus G.a G.b H f D j
    refine Or.inr ⟨h,D,q,R,partition G S A B P p u f D K rim atCut miss q land.inj land.exact,
      transportBack deep lt hi atCut land,↥L,inferInstance,Subtype.val,?_,
      rooted deep lo gap hi (by omega) atCut land⟩
    exact fun e ↦ ⟨e.property.1.1.1.1,e.property.2⟩

end GroupOptimization.GeneralDeltaIP.Rings
