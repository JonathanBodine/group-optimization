import GeneralDeltaIP.FlowAtlas.Bound
import GeneralDeltaIP.FlowAtlas.Compute
import GeneralDeltaIP.FlowOrder.Results
import GeneralDeltaIP.FlowToll.Results

/-! # Computing full signed root systems and orders for all quotient groups -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

open Atlas GroupConstrainedIP TrimodularIP.Margin

theorem atlasPrice : AtlasPrice := by
  intro G _ _ g e c K hk
  obtain ⟨F,P,hf,_,charge⟩ := Tolls.flowToll (Fintype.card G) c
  refine ⟨P,K*F,mul_pos hk hf,fun M ↦ ?_⟩
  obtain ⟨B,order⟩ := Orders.flowOrder M
  refine ⟨B,?_⟩
  intro r U hu Ω src J t hs hj ht ok pos
  have seed : Binary src (fun _ ↦ Seed.seed true) := bitData_iff.mp hs
  have data := bitData_iff.mp hj
  let m := fun i ↦ (keep (J i)).card
  let R := fun i ↦ roots (ok i)
  have num : Binary src (fun i ↦ .idx (J i).n) :=
    Binary.map seed data fun _ a ↦ a.snd.snd.fst.fst.snd.len
  have size := Binary.map seed num fun _ a ↦ Stable.WalkLP.statesCount a
  have recs := Binary.map seed data fun _ a ↦ records a ok
  have first := Binary.map seed (num.pair recs) fun _ a ↦
    startCode (m := m) (J := J) (R := R) a.fst a.snd
  have last := Binary.map seed (num.pair recs) fun _ a ↦
    stopCode (m := m) (J := J) (R := R) a.fst a.snd
  have price := Binary.map seed recs fun _ a ↦ billCode (m := m) (J := J) (R := R) U (K*F) a
  refine ⟨m,R,fun i ↦ Atlas.full (ok i),fun H ↦ ?_⟩
  let π := QuotientAddGroup.mk' H
  have surj : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  let _ := Fintype.ofSurjective π surj
  let d := (Fintype.equivFin (G ⧸ H)).symm
  let L := fun i ↦ labels (R i) H d
  have lab := Binary.map seed recs fun _ a ↦ labelCode (m := m) (J := J) (R := R) H d a
  obtain ⟨tag,y,hy,reply⟩ := charge
    (tail := fun i ↦ start (R i)) (head := fun i ↦ stop (R i)) (L := L)
    (w := fun i ↦ bill (R i) U (K*F)) (a := t)
    hs size.finish first.finish last.finish lab.finish price.finish ht
    (fun _ ↦ Fintype.card_le_of_surjective π surj) (fun i ↦ bill_nn (R i) U (K*F) (ok i)) pos
  have z := bitData_iff.mp hy
  have arg := (num.pair (first.pair last)).pair (price.pair (z.snd.pair (bitData_iff.mp ht)))
  have w := Binary.map seed arg fun _ a ↦
    lengthCode (m := m) (J := J) (R := R) (y := y) U (K*F) a.fst.fst a.fst.snd.fst
      a.fst.snd.snd a.snd.fst a.snd.snd.fst a.snd.snd.snd pos
  obtain ⟨p,plan,result⟩ := order
    (tail := fun i ↦ start (R i)) (head := fun i ↦ stop (R i)) (L := L)
    (w := fun i ↦ length4 (R i) (y i) (t i) U (K*F))
    hs size.finish first.finish last.finish lab.finish w.finish
    (fun i ↦ length_nn (R i) (y i) (t i) U (K*F) (ok i) (pos i))
  have out := Binary.map seed (z.snd.pair (bitData_iff.mp plan)) fun _ a ↦
    restoreCode (n := fun i ↦ (J i).n) (y := y) (p := p) H d e a.fst a.snd
  refine ⟨fun i ↦ tag i = true,fun i ↦ restore H (y i) (p i),bitData_iff.mpr ?_,fun i ↦ ⟨?_,?_⟩⟩
  · exact (z.fst.pair out).congr fun _ ↦ by simp
  · intro no
    exact survive (R i) H d (t i) U hu hf ((reply i).2 (by simpa using no))
  intro yes
  exact good (R i) H d (y i) (t i) U (K*F) (p i) (pos i)
    ((reply i).1 yes) (result i).1 (result i).2

end GroupOptimization.GeneralDeltaIP.Flow.Tables
