import GeneralDeltaIP.MarkTrack.Triangle
import GeneralDeltaIP.MarkTrack.Simple

/-! # The middle mark acquires an exterior triangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Layout

theorem flankedStep : FlankedStep := by
  intro ι V G E d m l W R A g Z st plan
  obtain ⟨a,b,c,ab,ac,bc,bd,lo,hi,mem,slot⟩ := plan
  have mid := st.pos.sorted 1 ab
  have ad : a.val < d := lt_trans ab bd
  obtain ⟨ii,jj,sep,adj⟩ := split_interval st.line (st.interval 0) (mem 1).1 (mem 1).2 mid
  let I := Z 0 ∩ Set.Iic (g 1 a)
  let J := Z 0 ∩ Set.Ioi (g 1 a)
  have xl : Joined G E (slice l A 0 a b I) :=
    slice_connected st ii ad bd ⟨(mem 1).1,Set.mem_Iic.mpr le_rfl⟩
      ⟨(mem 0).2,Set.mem_Iic.mpr lo.le⟩
  have yr : Joined G E (slice l A 2 b a J) :=
    slice_connected st jj bd ad ⟨(mem 1).2,Set.mem_Ioi.mpr mid⟩
      ⟨(mem 2).1,Set.mem_Ioi.mpr (mid.trans hi)⟩
  have dis : Disjoint (Z 0) (Z 1) := st.distinct 0 1 (by decide)
  have x : Disjoint (slice l A 0 a b I) (bundle l d A c (Z 1)) :=
    slice_bundle st 0 ac bc (dis.mono_left Set.inter_subset_left)
  have y : Disjoint (slice l A 2 b a J) (bundle l d A c (Z 1)) :=
    slice_bundle st 2 bc ac (dis.mono_left Set.inter_subset_left)
  obtain ⟨B,b₁,br,bj,bx,by',lb⟩ :=
    grow st (i := 0) (by decide) bc x y (part ..) (space st c 1)
      (bundle_connected st (st.interval 1) slot)
  obtain ⟨U,b₂,ur,uj,ux,uy,ru⟩ :=
    grow st (i := 2) (by decide) ac bx by' ((part ..).trans b₁) br bj
  exact triangle ab.ne ac bc
    ⟨Set.subset_union_left,slice_space st 0 a b Set.inter_subset_left,xl⟩
    ⟨Set.subset_union_left,slice_space st 2 b a Set.inter_subset_left,yr⟩
    ⟨((part ..).trans b₁).trans b₂,ur,uj⟩ (slice_sep st ab.ne ad bd sep) ux uy
    (adj.mono (fun _ h ↦ .inr (.inr h)) (fun _ h ↦ .inr (.inr h)))
    (lb.mono (fun _ h ↦ .inr (.inl h)) b₂)
    (ru.mono (fun _ h ↦ .inr (.inl h)) Set.Subset.rfl)

end GroupOptimization.GeneralDeltaIP.Mark
